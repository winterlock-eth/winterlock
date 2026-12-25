// Flat v1 wallet for a fresh local Safe. A reusable scoped credential can sign
// transactions and messages. The manager grants credentials and retires whole groups.
import {
  type Address, type Hex, type TransactionReceipt, bytesToHex, createWalletClient,
  encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes,
  type Transport, http, isAddressEqual, keccak256, parseAbi, parseAbiParameters, parseEventLogs, publicActions, toHex,
  zeroAddress, zeroHash,
} from 'viem'
import { hasVerifiedQuorum } from './signing-quorum'
import manifest from '../../../contracts/flat-owner.json'
import { shownName } from './account-networks'
import { assertWalletProfile, browserWallet } from './browser-profile'
import { isMemberCode } from './chain'
import { get, remove, setting, writeOfWallet, writeStrict } from './db'
import { DIRECT, EVM, type Derivation, derivation } from './derivation'
import { FLAT_DEPLOYER, flatMemberRuntime, flatWallet } from './flat-address'
import { ext } from './extension'
import { blockTime, flatDeadline } from './flat-deadline'
import { checkTestnetCode, flatNetworkName, flatRpcUrl, flatTestnets, isFlatTestnet } from './flat-networks'
import {
  type FlatIntent, type StoredIntent, bareIntent, checkIntentLive, checkIntentTarget, checkedIntent, intentOutcome,
  intentTx, loadIntent, paidSummary, storeIntent,
} from './flat-intent'
import { type PhoneKeys, PHONE_STEP, noManager, phoneGrant, phoneVote, phoneVoteRequest } from './flat-phone'
import { signFlatTree } from './flat-tree'
import { EMPTY_HEAD, flatBootstrap } from './flat-bootstrap'
import { checkCoApproval, parseFlatRequest } from './flat-request'
import { historyFloor, logBlocks } from './flat-chain-params'
import { type Execution, type FlatOutcome, FlatWaitingError, confirmation, consumedNonce, executionOf, finalBlock, isNotice, loggedExecution, outcomeId } from './flat-receipt'
import { type FlatQuote, deliverFlat, flatRelayUrl, flatTxJson, grantFlat, heldRefusal, sponsorFlat, withFlatRefund } from './flat-relay'
import { type Core, Refused, recordStatelessThen } from './keylog'
import { HistoryUnavailableError, LongReadError, isHistoryUnavailable, isPrunedHistory, readChainLogs } from './log-range'
import { FLAT_TEAM_VOTE_PREFIX, LockedError, type Sealed, assertUnlocked, isLocked, keyOf, openRecord } from './sealed'
import { MULTISEND, SAFE_ABI, type Call, type SafeTx, blobSignatureOf, contractSignature, encodeForCore, execCalldata, fromService, mostPaid, multiSendData, pack, stripMetadata } from './safe'
import { refuseWhilePhoneAsks } from './signer-exchange'
import type { VoteAsk } from './signer-request'
import { MODULES_ABI, SENTINEL, SLOTS, type SetupRefusal, settingRefusal, slotAddress } from './safe-settings'
import { SAFE_141, SAFE_141_CODE, initializer } from './solo'
import { teamSelfCall } from './takeover'

export const OWNER_ABI = parseAbi([
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'struct Row { Key key; bytes32 stamp; uint64 era; uint64 epoch; }',
  'struct Head { bytes32 digest; uint64 epoch; uint64 writes; }',
  'struct Signed { uint64 deadline; bytes proof; }',
  'event Written(uint128 indexed row, bytes32 indexed stamp, Key key)',
  'event GroupRetired(uint64 indexed group, uint64 epoch)',
  'function retireDigest(uint128,uint64,uint64) view returns (bytes32)',
  'function retireGroup(uint128,uint64,Signed,uint128)',
  'function planHash() view returns (bytes32)',
  'function active(bytes32) view returns (bool)',
  'function rowAt(uint128) view returns (Row)',
  'function head(uint64) view returns (Head)',
  'function editDigest(uint128,uint128,Key,bool,uint64) view returns (bytes32)',
  'function edit(uint128,uint128,Key,Signed,bytes,uint128)',
])
export const FACTORY_ABI = parseAbi([
  'event ProxyCreation(address indexed proxy,address singleton)',
  'function proxyCreationCode() pure returns (bytes)',
  'function createProxyWithNonce(address,bytes,uint256) returns (address)',
])
const MESSAGE_ABI = parseAbi(['function isValidSignature(bytes32 hash, bytes signature) view returns (bytes4)'])

const profile = manifest.profiles.leanSphincsF.id as Hex
// Serialize local profile creation across tabs, including guardian custody.
export const FLAT_VAULT_LOCK = 'flat-owner.v1'
const SETTING = FLAT_VAULT_LOCK
const PAYMENT = 'flat-payment.v1'
/** The record of a second signed payment, beside PAYMENT's: the next one, signed while the earlier
 * one's block isn't final yet (requireNextPayment). A new payment is only ever added to a free
 * record, and each record stays, its bytes unchanged, until its own outcome is final. */
const SECOND_PAYMENT = 'flat-payment.v1:2'
export const DEVICE = 1n << 64n // First row of a group independent of the manager
const RIGHTS = 8 | 16
// Team Safes' payment keys: rows DEVICE + 2 and up (DEVICE + 1 is the one-time tree's), rights TX only
export const TEAM_ROW = DEVICE + 2n
const TEAM_RIGHTS = 8

interface Device {
  deviceDerivation?: Derivation
  publicKey: Hex
  seed: Hex
  keptLeaves: Hex
}

export type FlatTree = { material: Hex; stamp: Hex; device: Hex; start: number }
// `intent` is missing only in records from before typed intents: a bare ETH payment or cancel.
type Held = { hash: Hex; safeTx: ReturnType<typeof flatTxJson>; signatures: Hex; url?: string; cosigner?: Address; intent?: StoredIntent }
/** A team Safe's payment key: scoped to `safe`, at `row` of the device's group 1. `registration` is
 * the stamp its grant writes. A device replacement retires group 1: the entry stays, marked
 * retired, without its key, so its row isn't used again. */
type Team = { chain: number; safe: Address; row: string; registration: Hex; key?: Device; retired?: true }

interface Keys extends Device {
  /** Only a phone's record names a holder (flat-phone.ts, PhoneKeys). */
  holder?: undefined
  // A prepared identity is not yet a wallet. Only explicit confirmation
  // of these addresses can submit or resume the initial enrollment.
  enrolling?: true
  /** The manager seed was drawn here and nothing has been sent with it yet: until its words are
   * checked, another length or a restored wallet can still take its place. */
  fresh?: true
  /** The person has written down this seed's recovery words and checked them, or typed them in. */
  wordsChecked?: true
  /** A wallet brought back by its words whose fresh payment key isn't on the network yet. Until
   * then the device fields hold the public key on the network alone, without its secret. */
  restoring?: true
  tree?: FlatTree & { held?: Held; installing?: boolean }
  manager: Hex
  managerDerivation?: Derivation
  /** The BIP-39 entropy of the recovery words: 32 bytes for 24 words, 16 for 12. */
  managerSeed: Hex
  chain: number
  /** A final block of the chain when these keys were made (finalBlock), so before the owner and
   * the Safe they derive could exist: where reads of their history start. Missing in profiles made
   * before it was recorded: the chain's deployment block stands in (walletFloor). */
  since?: string
  pending?: { device: Device; registration: Hex; head: Hex; expected: Hex; invalidate?: Hex }
  /** One payment key per team Safe, in the order granted. */
  teams?: Team[]
}

/** This wallet's record: the keys in this browser, or public keys of an offline phone. */
type Saved = Keys | PhoneKeys

/** The keys of a wallet that signs in this browser. */
export function browserKeys(k: Saved): Keys {
  if (k.holder === 'phone') throw new Refused('This wallet’s keys are on the phone. It can’t do this yet.')
  return k
}

export type Env = { db: IDBDatabase; core: Core }

export interface FlatAccount {
  verifiedQuorum?: boolean
  /** the offline phone holds the keys */
  holder?: 'phone'
  cosigner?: Address
  tree?: FlatTree
  held?: { hash: Hex; to: Address; value: bigint; total: bigint; receiver: Address }
  owner: Address
  safe: Address
  nonce: bigint
  balance: bigint
  registration: Hex
}

/** A team Safe's owner, by its code as the relayer's ownerOf reads it: a Winterlock signer (a
 * member: the pinned proxy prefix and a nonzero key), an ordinary key (no code) or another contract. */
export type TeamOwner = { address: Address; kind: 'winterlock' | 'key' | 'contract' }

/** A Safe with this wallet's signer among other owners. `registration` is this browser's payment
 * key for it, while its grant is live. */
export interface TeamAccount {
  owner: Address
  safe: Address
  owners: TeamOwner[]
  threshold: bigint
  nonce: bigint
  balance: bigint
  registration?: Hex
}

const stepNone = (_label: string) => {}

const LAG_TEXT = /header not found|block(?:\s+#?(?:0x[0-9a-f]+|\d+))?\s+not found|unsupported block number|unknown block|future block|block(?:\s+number)?\s+(?:is\s+)?(?:out of range|in the future)|beyond (?:current )?(?:head|latest) block/i

/** Whether `e` (or a cause in its chain) says the endpoint's node doesn't have the requested
 * block yet: -32001 ("Requested resource not found", "block not found"), or -32000 with a
 * block-behind message (e.g. Arbitrum Sepolia's "unsupported block number", or "header not
 * found" from drpc, 1rpc, or publicnode). Pruned history ("missing trie node", "historical
 * state", 4444), range-limit and gas-limit errors are not lag. */
export function lagging(e: unknown): boolean {
  if (isPrunedHistory(e)) return false
  let cur: unknown = e
  for (let i = 0; cur && i < 8; i++, cur = (cur as { cause?: unknown }).cause) {
    const code = (cur as { code?: unknown }).code
    const text = String((cur as { details?: unknown }).details || (cur as { message?: unknown }).message || '')
    if (code === -32001) return true
    if (code === -32000 && LAG_TEXT.test(text)) return true
  }
  return false
}

const READS = new Set([
  'eth_call', 'eth_getCode', 'eth_getBalance', 'eth_getStorageAt', 'eth_getTransactionCount',
  'eth_getTransactionReceipt', 'eth_getTransactionByHash', 'eth_getBlockByNumber', 'eth_getBlockByHash',
  'eth_getLogs', 'eth_blockNumber', 'eth_chainId',
])

// Active `whenShown` loops per transport `request` function so `patientHttp` doesn't nest its
// own lag-retry loop inside `whenShown`'s.
const outerRetries = new WeakMap<object, number>()

/** An endpoint whose read-only calls that meet a lagging node are asked again, `tries` times
 * `everyMs` apart (about 30 s); anything outside the read allow-list is never asked again. */
export function patientHttp(url: string, retryCount: number, tries = 15, everyMs = 2_000): Transport {
  const base = http(url, { retryCount, fetchOptions: { redirect: 'error' } })
  return (args) => {
    const t = base(args)
    const request = (async (req: { method: string; params?: unknown }, options?: unknown) => {
      const max = (outerRetries.get(request) ?? 0) > 0 ? 1 : tries
      for (let i = 1; ; i++) {
        try {
          return await (t.request as (r: unknown, o?: unknown) => Promise<unknown>)(req, options)
        } catch (e) {
          if (!READS.has(req.method) || !lagging(e) || i >= max) throw e
          await new Promise((r) => setTimeout(r, everyMs))
        }
      }
    }) as typeof t.request
    return { ...t, request }
  }
}

const clientFor = (url: string, pollingInterval: number, retryCount: number) =>
  createWalletClient({ transport: patientHttp(url, retryCount), pollingInterval, cacheTime: 0 }).extend(publicActions)

let network: number | undefined

/** The test network this wallet works on: its keys' chain, or the one chosen at its setup. */
export function selectFlatNetwork(chain: number) {
  if (!flatTestnets() || !isFlatTestnet(chain)) throw new Error(`Chain ${chain} isn’t one of this wallet’s test networks.`)
  network = chain
}

export const selectedFlatNetwork = () => network

/** A local gas sponsor sends the exact bytes that passed simulation. No
 * signer key is exported to the RPC. Never call this adapter on public chains.
 * A test networks build connects to the selected (or given) network instead:
 * reads only, through its RPC, and every write through the relayer. */
export async function connectFlat(target?: string | number) {
  if (flatTestnets()) {
    if (typeof target === 'string') throw new Error('The test networks wallet takes no local RPC.')
    return connectTestnet(target ?? network)
  }
  const url = target ?? (import.meta.env.VITE_FLAT_RPC || 'http://127.0.0.1:8545')
  const endpoint = new URL(String(url))
  if (endpoint.hostname !== '127.0.0.1' || endpoint.protocol !== 'http:') throw new Error('Expected local Anvil.')
  const client = clientFor(String(url), 100, 0)
  const chain = await client.getChainId()
  if (browserWallet && chain !== 31337) throw new Error('The browser wallet requires local chain 31337.')
  if (![31337, 31338].includes(chain) || !/^anvil/i.test(await client.transport.request({ method: 'web3_clientVersion' }))) throw new Error('Expected a local Anvil chain.')
  const relayer = flatRelayUrl()
  const account = relayer ? zeroAddress : (await client.getAddresses())[0]
  if (!account) throw new Error('No local gas payer.')
  const send = async (to: Address, data: Hex, value = 0n) => {
    if (relayer || flatRelayUrl()) throw new Error('Direct sends are disabled when using a relayer.')
    if (await client.getChainId() !== chain) throw new Error('The active chain changed.')
    const hash = await client.sendTransaction({ chain: null, account, to, data, value })
    const receipt = await client.waitForTransactionReceipt({ hash })
    if (receipt.status !== 'success') throw new Error('Local transaction reverted.')
    return receipt
  }
  return { chain, client, account, send, relayer, testnet: false }
}

/** A test network: its RPC must report its chain id; a relayer sends every write. The pinned
 * code is checked before each write or signature (addresses). */
async function connectTestnet(chain: number | undefined) {
  if (chain === undefined) throw new Error('Choose a network first.')
  const url = flatRpcUrl(chain)
  const relayer: string | undefined = flatRelayUrl()
  if (!relayer) throw new Error('The test networks need a relayer.')
  const client = clientFor(url, 1_000, 2)
  const id = await client.getChainId()
  if (id !== chain) throw new Error(`The RPC for ${flatNetworkName(chain)} is on chain ${id}.`)
  await readWritten(chain)
  const account: Address = zeroAddress
  const send = async (_to: Address, _data: Hex, _value = 0n): Promise<TransactionReceipt> => {
    throw new Error('Direct sends are disabled on the test networks.')
  }
  return { chain, client, account, send, relayer, testnet: true }
}

export type Local = Awaited<ReturnType<typeof connectFlat>>

export async function checkedCode(local: Local, address: Address, expected: string) {
  const code = await local.client.getCode({ address })
  if (!code || keccak256(code) !== expected) throw new Error(`Unexpected flat contract code at ${address}.`)
}

/** No code at the wallet's own contract, at the block read: not wrong code. A public endpoint
 * spreads reads across nodes, and one a block behind the relayer's doesn't show a contract the
 * relayer just deployed. */
export class NotShownError extends Error {
  constructor(chain: number, options?: ErrorOptions) {
    super(`${shownName(chain)}’s endpoint doesn’t show the wallet’s contract yet. Try again in a moment.`, options)
  }
}

/** How often, and how far apart, a test network's wallet reads its contracts again while the
 * endpoint doesn't show them: about 30 s in all. */
export const SHOWN_TRIES = 15
export const SHOWN_WAIT_MS = 2_000

/** `read` again on a test network while its endpoint doesn't show the wallet's contracts yet: no
 * code at the block read (NotShownError), or a lagging node (lagging: -32001, or -32000 naming a
 * block behind head such as Arbitrum Sepolia's "unsupported block number"). While this loop runs,
 * `patientHttp` does not nest its own lag retries. After `SHOWN_TRIES` tries, a persistent lag
 * error ends in NotShownError. */
export async function whenShown<T>(
  local: Pick<Local, 'chain' | 'testnet'> & { client?: { request?: unknown } },
  read: () => Promise<T>,
): Promise<T> {
  const req = typeof local.client?.request === 'function' ? local.client.request : undefined
  if (req) outerRetries.set(req, (outerRetries.get(req) ?? 0) + 1)
  try {
    for (let tries = 1; ; tries++) {
      try {
        return await read()
      } catch (e) {
        const behind = e instanceof NotShownError || lagging(e)
        if (!local.testnet || !behind) throw e
        if (tries >= SHOWN_TRIES) throw e instanceof NotShownError ? e : new NotShownError(local.chain, { cause: e })
      }
      await new Promise(r => setTimeout(r, SHOWN_WAIT_MS))
    }
  } finally {
    if (req) {
      const next = (outerRetries.get(req) ?? 1) - 1
      if (next > 0) outerRetries.set(req, next)
      else outerRetries.delete(req)
    }
  }
}

/** The block of the last write the wallet waited for on each test network, and when: for every
 * connection of this page, and in the extension for its other pages too (storage.session: a public
 * block number). A node behind it still has the state from before the write. */
const written = new Map<number, { block: bigint; at: number }>()
/** How long a write's block counts. A network still behind it then has dropped it, or its node has
 * stopped: the wallet reads what there is, rather than refuse for as long as the browser is open. */
export const WRITTEN_MS = 5 * 60_000
const writtenName = (chain: number) => `winterlock-written:${chain}`

/** Keeps the later of `block` and the one kept for `chain`. */
function keepWritten(chain: number, block: bigint, at: number) {
  const kept = written.get(chain)
  if (!kept || block > kept.block || at - kept.at >= WRITTEN_MS) written.set(chain, { block, at })
}

/** A write of `local`'s that this page waited for, in the block `block`. */
async function noteWritten(local: Local, block: bigint) {
  if (!local.testnet) return
  const at = Date.now()
  keepWritten(local.chain, block, at)
  // only the other pages lose it if this fails
  await ext()?.storage?.session?.set({ [writtenName(local.chain)]: { block: String(block), at } }).catch(() => {})
}

/** What another page of the extension kept for `chain`, for a new connection. */
async function readWritten(chain: number) {
  const name = writtenName(chain)
  const got = await ext()?.storage?.session?.get([name]).catch(() => undefined)
  const kept = got?.[name] as { block?: unknown; at?: unknown } | undefined
  if (typeof kept?.block === 'string' && /^\d+$/.test(kept.block) && typeof kept.at === 'number') keepWritten(chain, BigInt(kept.block), kept.at)
}

/** The latest block, never one before the network's last write (`written`): a node behind it
 * doesn't show the write yet (NotShownError, which whenShown waits out for a bounded time). */
async function shownBlock(local: Local): Promise<bigint> {
  const blockNumber = await local.client.getBlockNumber()
  const kept = local.testnet ? written.get(local.chain) : undefined
  if (kept && blockNumber < kept.block && Date.now() - kept.at < WRITTEN_MS) throw new NotShownError(local.chain)
  return blockNumber
}

/** The member created with this manager key, and no other contract, at `blockNumber` (else the
 * latest block). */
export async function checkedMember(local: Local, owner: Address, manager: Hex, blockNumber?: bigint) {
  const code = await local.client.getCode({ address: owner, blockNumber })
  if (!code && local.testnet) throw new NotShownError(local.chain)
  if (!code || keccak256(code) !== keccak256(flatMemberRuntime(manager))) throw new Error(`Unexpected flat contract code at ${owner}.`)
}

/** Safe's v1.4.1 code the wallet expects on `chain`: the canonical release on a test network, the
 * locally compiled one on Anvil. */
const safePins = (chain: number): Record<string, string> => isFlatTestnet(chain) ? SAFE_141_CODE : __LOCAL_SAFE_PINS__!

export async function addresses(local: Local, manager: Hex, requireBootstrap = true) {
  const { client } = local
  if (await client.getChainId() !== local.chain) throw new Error('The active chain changed.')
  if (local.testnet) {
    // Every shared flat contract and Safe's canonical release, with the chain id, in one call.
    await checkTestnetCode(client, local.chain)
    const code = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    return flatWallet(manager, code)
  }
  const contracts = manifest.contracts
  await Promise.all([
    checkedCode(local, FLAT_DEPLOYER, manifest.deployerRuntimeKeccak256),
    ...[contracts.FlatSafeOwner, ...(requireBootstrap ? [contracts.LeanSphincsProfile, contracts.LeanSphincsFVerifier] : [])]
      .map(c => checkedCode(local, getAddress(c.address), c.runtimeKeccak256)),
  ])
  if (browserWallet) {
    const pins = __LOCAL_SAFE_PINS__!
    await Promise.all([
      checkedCode(local, SAFE_141.factory, pins.SafeProxyFactory),
      checkedCode(local, SAFE_141.singletonL2, pins.SafeL2),
      checkedCode(local, SAFE_141.fallbackHandler, pins.CompatibilityFallbackHandler),
      checkedCode(local, MULTISEND.address, pins.MultiSendCallOnly),
    ])
  }
  // Local Safe builds include their own compiler metadata in CREATE2.
  const code = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
  return flatWallet(manager, code)
}

const incomplete = () => new Error('The saved keys are incomplete. Nothing was signed.')
/** A browser's record without its device key: only a replacement, which the manager signs, goes on. */
const lacksDevice = (k: Saved) => k.holder !== 'phone' && !k.pending && !(k.seed && k.keptLeaves)

async function savedKeys(db: IDBDatabase) {
  const raw = await get<{ key: string; sealed?: Sealed; value?: Saved }>(db, 'settings', SETTING)
  if (!raw) return
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid local device seal.')
  const { value } = await openRecord(db, 'settings', raw)
  if (!value) throw new Error('Missing local device keys.')
  const { managerSeed, seed, keptLeaves } = value as Partial<Keys>
  // A missing seed never makes a phone's wallet, and a phone's wallet never has one.
  if (value.holder === undefined ? !managerSeed : value.holder !== 'phone' || managerSeed || seed || keptLeaves) throw incomplete()
  return value
}

export async function sendFlatBatch(local: Local, calls: Call[]) {
  const code = await local.client.getCode({ address: MULTISEND.address })
  if (!code || keccak256(stripMetadata(hexToBytes(code))) !== MULTISEND.codeWithoutMetadataHash)
    throw new Error('Unexpected MultiSendCallOnly code.')
  return local.send(MULTISEND.address, multiSendData(calls))
}

export async function stored(db: IDBDatabase) {
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  const keys = await savedKeys(db)
  if (!keys) throw new Error('Create a flat wallet first.')
  if (lacksDevice(keys)) throw incomplete()
  return keys
}

/** The first block where this wallet's owner or Safe can appear (flat-chain-params.ts, historyFloor). */
function walletFloor(k: Pick<Keys, 'chain' | 'since'>) {
  return historyFloor(k.chain, k.since === undefined ? undefined : BigInt(k.since))
}

/** Where reads of the wallet's history on `chain` start: the block it recorded before its contracts
 * existed, or the chain's deployment block. */
export async function flatHistoryStart(db: IDBDatabase, chain: number) {
  const k = await stored(db)
  if (k.chain !== chain) throw new Error('This test profile belongs to a different local chain.')
  return walletFloor(k)
}

/** Where reads of `safe`'s history on `local`'s chain start: the wallet's first block
 * (`flatHistoryStart`) when `safe` is the wallet's own Safe; undefined for any other Safe
 * (a team Safe may predate this wallet). */
export async function flatSafeHistoryStart(db: IDBDatabase, local: Pick<Local, 'chain' | 'client'>, safe: Address): Promise<bigint | undefined> {
  const k = await stored(db)
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const code = await local.client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
  return isAddressEqual(flatWallet(k.manager, code).safe, safe) ? walletFloor(k) : undefined
}

function deviceKey(k: Device) {
  return { derivation: derivation(k.deviceDerivation), publicKey: hexToBytes(k.publicKey), seed: hexToBytes(k.seed), keptLeaves: hexToBytes(k.keptLeaves) }
}

export function context(chain: number, owner: Address, plan: Hex, row: bigint, stamp: Hex) {
  return hexToBytes(encodeAbiParameters(parseAbiParameters('uint64,address,bytes32,uint128,bytes32'), [BigInt(chain), owner, plan, row, stamp]))
}

/** The wallet on the network isn't as its keys made it: its `manager` (or how it checks signatures),
 * or its `safe`'s signers. */
export class WalletChangedError extends Error {
  constructor(readonly what: 'manager' | 'safe', message: string) {
    super(message)
  }
}

export async function readMember(local: Local, owner: Address, manager: Hex, blockNumber: bigint) {
  const { client, chain } = local
  await checkedMember(local, owner, manager, blockNumber)
  const member = { address: owner, abi: OWNER_ABI, blockNumber }
  const [plan, active, root, row] = await Promise.all([
    client.readContract({ ...member, functionName: 'planHash' }),
    client.readContract({ ...member, functionName: 'active', args: [profile] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [0n] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [DEVICE] }),
  ])
  const bootstrap = flatBootstrap(chain, owner, profile, manager)
  if (!active || plan !== bootstrap.plan || root.key.material !== manager || root.key.profile !== profile ||
      root.key.rights !== 3 || root.stamp !== bootstrap.stamp) throw new WalletChangedError('manager', 'The flat manager or verifier changed.')
  return { member, row, plan }
}

/** A Safe checkSafeSetup refused: its message, and `reason`, why (lib/safe-settings.ts, SetupRefusal),
 * for a screen that says it in its own words. */
export class SafeSetupError extends Error {
  constructor(message: string, readonly reason: SetupRefusal) {
    super(message)
  }
}

/** The pinned Safe proxy and singleton (Safe v1.4.1 L2), no guard, no module, the canonical fallback handler.
 * A team Safe was never set up by this wallet, so its refusals say what the wallet doesn't sign for.
 * Each refusal is a SafeSetupError, its reason the first that applies (lib/safe-settings.ts,
 * settingRefusal), or `guard` or `handler` for a word with more than an address in it. */
async function checkSafeSetup(local: Local, safe: Address, blockNumber: bigint, team = false) {
  const { client } = local
  const pins = safePins(local.chain)
  if (!pins) throw new Error('This build pins no Safe code for this chain.')
  const [code, slot] = await Promise.all([
    client.getCode({ address: safe, blockNumber }),
    client.getStorageAt({ address: safe, slot: '0x0', blockNumber }),
  ])
  if (!code && !team && local.testnet) throw new NotShownError(local.chain)
  if (!code || keccak256(code) !== pins.SafeProxy || !slot || BigInt(slot) !== BigInt(SAFE_141.singletonL2))
    throw new SafeSetupError(team ? 'The wallet doesn’t sign for this Safe’s version.' : `The ${local.testnet ? '' : 'local '}Safe proxy or singleton changed.`, 'version')
  const [guard, handler, [modules, next]] = await Promise.all([
    client.getStorageAt({ address: safe, slot: SLOTS.guard, blockNumber }),
    client.getStorageAt({ address: safe, slot: SLOTS.fallbackHandler, blockNumber }),
    client.readContract({ address: safe, abi: MODULES_ABI, functionName: 'getModulesPaginated', args: [SENTINEL, 1n], blockNumber }),
  ])
  if (!guard || BigInt(guard) !== 0n || !handler || BigInt(handler) !== BigInt(SAFE_141.fallbackHandler) ||
      modules.length || next !== SENTINEL) {
    const reason = settingRefusal({ modules: [...modules], moreModules: next !== SENTINEL, guard: slotAddress(guard), moduleGuard: null, fallbackHandler: slotAddress(handler) })
    throw new SafeSetupError(team
      ? 'This Safe has a module, a guard or its own handler, which the wallet doesn’t sign for.'
      : 'The local Safe guard, modules or fallback handler changed.', reason ?? (!guard || BigInt(guard) !== 0n ? 'guard' : 'handler'))
  }
}

export async function readSafe(local: Local, safe: Address, owner: Address, blockNumber: bigint, cosigner?: Address) {
  const { client } = local
  if (browserWallet) await checkSafeSetup(local, safe, blockNumber)
  const wallet = { address: safe, abi: SAFE_ABI, blockNumber }
  const [owners, threshold, nonce, balance] = await Promise.all([
    client.readContract({ ...wallet, functionName: 'getOwners' }),
    client.readContract({ ...wallet, functionName: 'getThreshold' }),
    client.readContract({ ...wallet, functionName: 'nonce' }),
    client.getBalance({ address: safe, blockNumber }),
  ])
  const expected = cosigner ? [owner, cosigner] : [owner]
  if (cosigner === owner || owners.length !== expected.length || !expected.every(a => owners.includes(a)) ||
      threshold !== BigInt(expected.length)) throw new WalletChangedError('safe', 'The Safe owner or threshold changed.')
  if (cosigner && await client.getCode({ address: cosigner, blockNumber }))
    throw new Error('Expected an EOA co-signer.')
  return { nonce, balance }
}

function ownerKind(code: Hex | undefined): TeamOwner['kind'] {
  if (!code || code === '0x') return 'key'
  return isMemberCode(code) ? 'winterlock' : 'contract'
}

/** A Safe's owners, each classified, its threshold, nonce and balance, at one block. */
async function teamOwners(local: Local, safe: Address, blockNumber: bigint) {
  const { client } = local
  const wallet = { address: safe, abi: SAFE_ABI, blockNumber }
  const [owners, threshold, nonce, balance] = await Promise.all([
    client.readContract({ ...wallet, functionName: 'getOwners' }),
    client.readContract({ ...wallet, functionName: 'getThreshold' }),
    client.readContract({ ...wallet, functionName: 'nonce' }),
    client.getBalance({ address: safe, blockNumber }),
  ])
  const kinds = await Promise.all(owners.map(async address =>
    ({ address, kind: ownerKind(await client.getCode({ address, blockNumber })) })))
  return { owners: kinds, threshold, nonce, balance }
}

/** A team Safe: the pinned setup always (checkSafeSetup), any threshold, `owner` among its owners,
 * and each owner classified. */
export async function readTeamSafe(local: Local, safe: Address, owner: Address, blockNumber: bigint) {
  await checkSafeSetup(local, safe, blockNumber, true)
  const read = await teamOwners(local, safe, blockNumber)
  if (!read.owners.some(o => o.address === owner)) throw new Error('This wallet’s signer isn’t an owner of this Safe.')
  return read
}

const VERSION_ABI = parseAbi(['function VERSION() view returns (string)'])

/** A Safe as Adding a Safe reads it, at the latest block, before any key is made: why the wallet
 * doesn't sign for it (`refused`, checkSafeSetup's SafeSetupError reason: lib/safe-settings.ts,
 * SetupRefusal), else its owners, each classified (a label: a Winterlock signer is recognised by
 * its code alone), its threshold, and whether `owner` is one of them. An address with no Safe, or
 * one that doesn't answer as a Safe does, throws. */
export async function readJoin(local: Local, safe: Address, owner: Address): Promise<{ refused?: SetupRefusal; owners?: TeamOwner[]; threshold?: number; signer: boolean }> {
  const { client } = local
  const blockNumber = await client.getBlockNumber()
  const code = await client.getCode({ address: safe, blockNumber })
  if (!code || code === '0x') throw new Error('There’s no Safe at this address on this network.')
  const refused = await checkSafeSetup(local, safe, blockNumber, true).then(
    () => undefined,
    (e) => {
      if (e instanceof SafeSetupError) return e.reason
      throw e
    },
  )
  if (refused === 'version') {
    await client.readContract({ address: safe, abi: VERSION_ABI, functionName: 'VERSION', blockNumber })
      .catch(() => { throw new Error('This address doesn’t answer as a Safe does.') })
    return { refused, signer: false }
  }
  const { owners, threshold } = await teamOwners(local, safe, blockNumber)
  return { ...refused ? { refused } : {}, owners, threshold: Number(threshold), signer: owners.some(o => o.address === owner) }
}

async function live(local: Local, k: Saved, cosigner?: Address) {
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe } = await addresses(local, k.manager)
  // The contracts exist, so a block without them is one the endpoint's node hadn't seen yet.
  const { blockNumber, row, plan, wallet } = await whenShown(local, async () => {
    const blockNumber = await shownBlock(local)
    const [{ row, plan }, wallet] = await Promise.all([
      readMember(local, owner, k.manager, blockNumber), readSafe(local, safe, owner, blockNumber, cosigner),
    ])
    return { blockNumber, row, plan, wallet }
  })
  const state: FlatAccount = { owner, safe, ...wallet, registration: row.stamp }
  if (cosigner) state.cosigner = cosigner
  if (k.holder) state.holder = k.holder
  return { blockNumber, state, row, ctx: context(local.chain, owner, plan, DEVICE, row.stamp) }
}

export async function signingState(local: Local, k: Saved, cosigner?: Address) {
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  return registrationState(local, k, cosigner)
}

async function registrationState(local: Local, k: Saved, cosigner?: Address) {
  if (k.pending) throw new Error('Open the local wallet again to finish device replacement.')
  const { blockNumber, row, state, ctx } = await live(local, k, cosigner)
  if (row.stamp === zeroHash || row.key.profile !== profile || row.key.material !== k.publicKey || row.key.rights !== RIGHTS || row.key.scope !== state.safe)
    throw new Error('This device is no longer authorized for this Safe.')
  if (k.tree) {
    const { material, stamp, device, start, held, installing } = k.tree
    const tree = { material, stamp, device, start }
    // A lost enrollment response is reconciled from the exact predicted
    // stamp. An empty row permits retry only through the enrollment screen.
    if (!installing || (await local.client.readContract({
      address: state.owner, abi: OWNER_ABI, functionName: 'rowAt', args: [DEVICE + 1n], blockNumber,
    })).stamp === stamp) state.tree = tree
    if (held) {
      const tx = fromService(held.safeTx)
      if (tx.nonce === state.nonce)
        state.held = { hash: held.hash, to: tx.to, value: tx.value, total: mostPaid(tx), receiver: tx.refundReceiver }
    }
  }
  return { blockNumber, state, ctx }
}

const CONFIGURED = 'flat-configured.v1:'
const CONFIGURED_ABI = parseAbi(['event Configured(bytes32 indexed id, bool enabled)'])
/** The most eth_getLogs requests one read spends catching up an owner's configuration history. */
const CONFIGURED_REQUESTS = 100
type Configuration = { id: Hex; enabled: boolean }

/** The owner's Configured events from the wallet's first block to `blockNumber`, in order. The part
 * that is final is kept, sealed, so that a later read starts where this one ended. A long gap is
 * caught up over several reads, and refused until then. */
export async function flatConfigurations(db: IDBDatabase, local: Pick<Local, 'chain' | 'client'>, k: Pick<Keys, 'chain' | 'since'>,
  owner: Address, blockNumber: bigint): Promise<Configuration[]> {
  const { client, chain } = local
  const key = CONFIGURED + chain + ':' + owner
  let kept = await setting<{ to: string; hash: Hex; events: Configuration[] }>(db, key)
  // Another chain under the same id (a restarted Anvil) or a deep reorganization: read it all again.
  if (kept && (await client.getBlock({ blockNumber: BigInt(kept.to) }).catch(() => undefined))?.hash !== kept.hash) kept = undefined
  const floor = walletFloor(k)
  const start = kept ? BigInt(kept.to) + 1n : floor
  const head = await finalBlock(client, chain)
  const final = head < blockNumber ? head : blockNumber
  const read = async (fromBlock: bigint, toBlock: bigint) => (await readChainLogs(chain, range => client.getContractEvents({
    address: owner, abi: CONFIGURED_ABI, eventName: 'Configured', strict: true, ...range,
  }), { fromBlock, toBlock, floor, maxRequests: CONFIGURED_REQUESTS })).map(e => ({ id: e.args.id, enabled: e.args.enabled }))
  let events = kept?.events ?? []
  if (start <= final) {
    const step = BigInt(CONFIGURED_REQUESTS) * logBlocks(chain)
    const to = start + step - 1n < final ? start + step - 1n : final
    events = [...events, ...await read(start, to)]
    const { hash } = await client.getBlock({ blockNumber: to })
    await writeStrict(db, 'settings', [{ key, value: { to: String(to), hash, events } }])
    if (to < final) throw new LongReadError(`The owner's configuration history is read up to block ${to} of ${final}.`)
  }
  return [...events, ...await read(start > final ? start : final + 1n, blockNumber)]
}

export async function readFlat(env: Env, local: Local, cosigner?: Address) {
  const k = await stored(env.db)
  const { state, blockNumber } = await signingState(local, k, cosigner)
  // Only the local browser profile pins the entire Safe setup. Checking this
  // device alone would miss other signing algorithms admitted by the manager.
  if (browserWallet && !cosigner) {
    // Unreadable history leaves the Safe unverified, as an extra configuration does.
    const events = await flatConfigurations(env.db, local, k, state.owner, blockNumber).catch(() => [])
    // Conservative for this profile: any additional configuration needs a new check.
    if (events.length === 1 && events[0].enabled && events[0].id === profile) {
      // readSafe and readMember checked the one-owner Safe, threshold, modules
      // and pinned leanSPHINCS implementation at this block.
      state.verifiedQuorum = hasVerifiedQuorum({
        threshold: 1, modules: 0, verdict: { kind: 'protected' },
        signers: [{ address: state.owner, kind: 'hash-based', quantumSafe: true }],
      })
    }
  }
  return state
}

/** Persist both local test keys before deployment. An interrupted enrollment
 * resumes from the live rows. Never recreate a revoked or retired grant. */
export function setupFlat(env: Env, manager: Core, local: Local, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => enroll(env, manager, local, step))
}

/** Retire all siblings before installing a device in the next epoch. Persist
 * the fresh secret and expected stamp first so a lost receipt is recoverable. */
export function replaceFlatDevice(env: Env, manager: Core, local: Local, reviewed: FlatAccount, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => enroll(env, manager, local, step, reviewed))
}

/** Writes the wallet's keys again, only while they are still in this browser: a wallet deleted in
 * another tab, while this one waited for the chain or the relayer, stays deleted (#396). */
const saveKeys = (db: IDBDatabase, value: Saved) => writeOfWallet(db, SETTING, [{ key: SETTING, value }], 'put', '')

async function newDevice(core: Core): Promise<Device> {
  const seed = crypto.getRandomValues(new Uint8Array(32))
  const device = await core.call<{ publicKey: Uint8Array; keptLeaves: Uint8Array }>('newDeviceKey', { seed, derivation: EVM })
  return { deviceDerivation: EVM, publicKey: bytesToHex(device.publicKey), seed: bytesToHex(seed), keptLeaves: bytesToHex(device.keptLeaves) }
}

export type WordCount = 12 | 24
const seedWords = (k: Pick<Keys, 'managerSeed'>): WordCount => hexToBytes(k.managerSeed).length === 32 ? 24 : 12

/** A new manager key from the seed of `words` recovery words, 24 unless the person chose 12. */
async function newManager(manager: Core, words: WordCount) {
  const seed = crypto.getRandomValues(new Uint8Array(words === 24 ? 32 : 16))
  const material = await manager.call<Uint8Array>('openFlatManager', { seed, derivation: EVM })
  const made = { manager: bytesToHex(material), managerDerivation: EVM as Derivation, managerSeed: bytesToHex(seed) }
  seed.fill(0)
  return made
}

async function createKeys({ db, core }: Env, manager: Core, local: Local, step: typeof stepNone, review = false, words: WordCount = 24) {
  step('Creating and encrypting the manager and device keys')
  const { chain } = local
  // Read before the keys exist: no contract of theirs can be in a block at or under it.
  const since = String(await finalBlock(local.client, chain))
  const value: Keys = {
    ...(review ? { enrolling: true as const, fresh: true as const } : {}), ...await newManager(manager, words), chain, since, ...await newDevice(core),
  }
  // nothing in a browser whose lock was deleted meanwhile
  await writeOfWallet(db, 'vault', [{ key: SETTING, value }], 'add', '')
  return stored(db)
}

/** Whether the keys' seed can still be replaced: made here, its words not checked, so its address
 * was never shown, and nothing sent with it. */
const replaceable = (k: Saved) => k.holder !== 'phone' && !!k.enrolling && !!k.fresh && !k.wordsChecked && !k.pending && !k.tree

/** What the screens need to know of the keys in this browser, without a secret: null before there
 * are any. `unwritten`: a setup whose words aren't checked yet, so nothing has been made. `words`:
 * null where a phone holds the keys (flat-phone.ts): their words are the phone's, and this browser
 * has none to show, check or choose. */
export async function walletKeys(db: IDBDatabase): Promise<{ chain: number; words: WordCount | null; checked: boolean; enrolling: boolean; restoring: boolean; unwritten: boolean } | null> {
  const k = await savedKeys(db)
  if (!k) return null
  if (k.holder === 'phone') return { chain: k.chain, words: null, checked: true, enrolling: !!k.enrolling, restoring: false, unwritten: false }
  return { chain: k.chain, words: seedWords(k), checked: !!k.wordsChecked, enrolling: !!k.enrolling, restoring: !!k.restoring, unwritten: replaceable(k) }
}

/** This wallet's recovery words, from the seed its manager key is derived from, checked against that
 * key first. `replaceable`: another length can still be chosen (chooseWords). The caller shows them
 * and keeps them nowhere. */
export async function recoveryWords(env: Env, manager: Core) {
  const k = browserKeys(await stored(env.db))
  const seed = hexToBytes(k.managerSeed)
  try {
    await manager.call('openFlatManager', { seed, derivation: k.managerDerivation, expected: hexToBytes(k.manager) })
    return { words: await manager.call<string[]>('managerWords', { seed }), checked: !!k.wordsChecked, replaceable: replaceable(k) }
  } finally {
    seed.fill(0)
  }
}

/** A setup's seed drawn again for `words` words, while it can still be replaced. */
export function chooseWords(env: Env, manager: Core, local: Local, words: WordCount) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const k = browserKeys(await stored(env.db))
    if (seedWords(k) === words) return
    if (!replaceable(k) || k.chain !== local.chain) throw new Error('This wallet’s recovery words can’t be changed any more.')
    const since = String(await finalBlock(local.client, local.chain))
    const value: Keys = { ...k, ...await newManager(manager, words), since }
    assertUnlocked(env.db)
    await saveKeys(env.db, value)
  })
}

/** Keeps, sealed, that the person has checked the written words. */
export function markWordsChecked(db: IDBDatabase) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const k = browserKeys(await stored(db))
    if (!k.wordsChecked) await saveKeys(db, { ...k, wordsChecked: true })
  })
}

/** What a setup's review names: this browser's device key, or the manager of the phone that keeps
 * the keys. */
export type Enrollment = { chain: number; owner: Address; safe: Address; device?: Hex; phone?: Hex }

const reviewedKey = (k: Saved) => k.holder === 'phone' ? { phone: k.manager } : { device: k.publicKey }
const isReviewed = (k: Saved, { chain, device, phone }: Enrollment) =>
  !!k.enrolling && k.chain === chain && (k.holder === 'phone' ? k.manager === phone : k.publicKey === device)

/** Prepare keys under the same lock as enrollment, without any chain write.
 * A reload always reviews the same sealed identity, even after a lost reply. */
export async function prepareEnrollment(env: Env, manager: Core, local: Local, step = stepNone, words: WordCount = 24): Promise<Enrollment> {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    await assertWalletProfile(env.db)
    assertUnlocked(env.db)
    if (!keyOf(env.db)) throw new Error('Unlock the wallet first.')
    await requireNoPayment(env.db)
    const keys = await savedKeys(env.db) ?? await createKeys(env, manager, local, step, true, words)
    if (!keys.enrolling || keys.chain !== local.chain || keys.pending || keys.tree)
      throw new Error('This profile cannot start a new enrollment.')
    const { owner, safe } = await addresses(local, keys.manager)
    return { chain: local.chain, owner, safe, ...reviewedKey(keys) }
  })
}

/** The wallet of the phone whose setup code gave `manager`, for review. Nothing is kept until the
 * setup is confirmed. */
export async function preparePhoneEnrollment(env: Env, local: Local, manager: Hex): Promise<Enrollment> {
  await requireNewWallet(env.db)
  const { owner, safe } = await addresses(local, manager)
  return { chain: local.chain, owner, safe, phone: manager }
}

async function requireNewWallet(db: IDBDatabase) {
  await assertWalletProfile(db)
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  await requireNoPayment(db)
  if (await savedKeys(db)) throw new Error('This profile cannot start a new enrollment.')
}

/** Drop a phone's setup that no reply has come back for: nothing of it was submitted. */
export function dropPhoneEnrollment(env: Env, review: Enrollment) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    assertUnlocked(env.db)
    const keys = await savedKeys(env.db)
    if (!keys) return
    if (keys.holder !== 'phone' || !isReviewed(keys, review)) throw new Error('The reviewed enrollment changed.')
    if (keys.publicKey) throw new Error('Your phone approved this wallet already. Hold to create it.')
    await remove(env.db, 'settings', SETTING)
  })
}

async function savePhone({ db }: Env, local: Local, { owner, safe, phone }: Enrollment) {
  await requireNewWallet(db)
  const { client, chain } = local
  const since = String(await finalBlock(client, chain))
  // Set up before, perhaps with another browser: the wallet's history is older than this record.
  const codes = await Promise.all([owner, safe].map(address => client.getCode({ address })))
  const value: PhoneKeys = { holder: 'phone', enrolling: true, manager: phone!, chain, ...(codes.some(Boolean) ? {} : { since }) }
  // as a browser's own keys are first written (createKeys): only into a vault that is still there
  await writeOfWallet(db, 'vault', [{ key: SETTING, value }], 'add', '')
}

export async function confirmEnrollment(env: Env, manager: Core, local: Local, review: Enrollment, step = stepNone) {
  await refuseWhilePhoneAsks()
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    await assertWalletProfile(env.db)
    await requireNoPayment(env.db)
    if (review.phone && !await savedKeys(env.db)) await savePhone(env, local, review)
    // before anything is sent: from here the seed stays, even if the reply is lost
    const prepared = await stored(env.db)
    if (prepared.holder !== 'phone' && prepared.fresh && prepared.publicKey === review.device) await saveKeys(env.db, { ...prepared, fresh: undefined })
    const state = await enroll(env, review.phone ? noManager : manager, local, step, undefined, undefined, review)
    const keys = await stored(env.db)
    if (!isReviewed(keys, review)) throw new Error('The reviewed enrollment changed.')
    delete keys.enrolling
    if (keys.holder === 'phone') {
      delete keys.asked
      delete keys.granted
    }
    await saveKeys(env.db, keys)
    return state
  })
}

async function enroll(env: Env, manager: Core, local: Local, step: typeof stepNone, reviewed?: FlatAccount, invalidate?: Hex, enrollment?: Enrollment) {
  const { db, core } = env
  const { client, chain, send } = local
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  if (await get(db, 'settings', 'flat-phone.v1')) throw new Error('Use a separate Android Signer profile.')
  if (await get(db, 'settings', 'flat-guardian.v1')) throw new Error('Keep the guardian in a separate vault.')
  let keys = await savedKeys(db)
  if (enrollment) {
    if (!keys || keys.pending || keys.tree || !isReviewed(keys, enrollment))
      throw new Error('The reviewed enrollment changed.')
  } else if (keys?.enrolling) throw new Error('Confirm the wallet setup first.')
  if (!keys) {
    if (reviewed) throw new Error('Open your local wallet first.')
    keys = await createKeys(env, manager, local, step)
  } else {
    if (keys.chain !== chain) throw new Error('This test profile belongs to a different local chain.')
    if (!enrollment) browserKeys(keys)
    if (keys.holder !== 'phone') await manager.call('openFlatManager', {
      seed: hexToBytes(keys.managerSeed), derivation: keys.managerDerivation, expected: hexToBytes(keys.manager),
    })
  }
  const initial = keys
  step(local.testnet ? `Checking the contracts on ${flatNetworkName(chain)}` : 'Checking the local deployment')
  const { owner, safe, creation, data } = await addresses(local, initial.manager)
  if (enrollment && (enrollment.owner !== owner || enrollment.safe !== safe))
    throw new Error('The reviewed wallet address changed.')
  const replacing = !!(reviewed || initial.pending)
  if (!replacing && lacksDevice(initial)) throw incomplete()
  if (replacing) {
    // Only the specifically reviewed revocation may proceed while its
    // approval is outstanding. An interrupted replacement carries that hash.
    invalidate ??= initial.pending?.invalidate
    if (!invalidate) await requireNoPayment(db)
    else {
      const payment = await pendingPayment(db, local)
      const registration = initial.pending?.registration ?? reviewed?.registration
      if (!payment && initial.pending && !reviewed) {
        // The user can check the chain before reopening after a lost
        // replacement receipt. Only the authenticated archive of this
        // exact approval can stand in for the removed pending record.
        const key = outcomeKey(chain, safe, invalidate, initial.pending.registration)
        const record = await get<{ key: string; sealed?: Sealed; value?: { saved: PendingPayment } }>(db, 'settings', key)
        const archived = record?.sealed && !('value' in record) && (await openRecord(db, 'settings', record)).value?.saved
        if (!archived || archived.hash !== invalidate || archived.registration !== registration || archived.safe !== safe)
          throw new Error('Missing the verified outcome for this replacement.')
      } else if (!payment || payment.hash !== invalidate || payment.safe !== safe || payment.registration !== registration)
        throw new Error('Review the pending payment before replacing the key.')
    }
  }
  const { relayer } = local
  if (relayer !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const [ownerCode, safeCode] = await Promise.all([client.getCode({ address: owner }), client.getCode({ address: safe })])
  if (enrollment) {
    // Refuse to deploy the counterpart of an unexpected existing contract.
    await whenShown(local, async () => {
      const block = await shownBlock(local)
      if (ownerCode) await readMember(local, owner, initial.manager, block)
      if (safeCode) await readSafe(local, safe, owner, block)
    })
    assertUnlocked(db)
  }
  if (replacing && (!ownerCode || !safeCode)) throw new Error('The previous owner or Safe is missing.')
  if (!relayer && !ownerCode) {
    step('Deploying the flat owner')
    await send(FLAT_DEPLOYER, data)
  }
  if (!relayer && !safeCode) {
    step('Creating a single-owner Safe')
    const call = encodeFunctionData({
      abi: FACTORY_ABI, functionName: 'createProxyWithNonce',
      args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
    })
    await send(SAFE_141.factory, call)
  }

  // The sponsor may deploy either or both contracts in the same transaction
  // as the edit. Validate every part that exists before signing anything, at
  // a block that shows it: a resumed setup can read one node with a contract
  // and another still a block behind it.
  const hasSafe = !!safeCode || !relayer
  const { block, existing } = await whenShown(local, async () => {
    const block = await shownBlock(local)
    const existing = ownerCode || !relayer ? await readMember(local, owner, initial.manager, block) : undefined
    if (hasSafe) await readSafe(local, safe, owner, block)
    return { block, existing }
  })
  const registration = existing?.row.stamp ?? zeroHash
  if (reviewed && (reviewed.owner !== owner || reviewed.safe !== safe || reviewed.registration !== registration))
    throw new Error('The device registration changed. Open the wallet again.')
  const verify = async () => (await registrationState(local, await stored(db))).state
  // A phone set up before, perhaps with another browser, answers with the key it made then.
  const unread = initial.holder === 'phone' && !initial.publicKey
  if (!replacing && registration !== zeroHash && hasSafe && !unread) return verify()
  // Retirement, grant and possession all name this one deadline.
  let deadline = await flatDeadline(client, block)
  const bootstrap = flatBootstrap(chain, owner, profile, initial.manager)
  const ctx = context(chain, owner, bootstrap.plan, 0n, bootstrap.stamp)
  // A grant can predate Safe creation. Only sign its already consumed
  // original head again in that case, never another live edit for repair.
  const repairSafe = (!hasSafe || unread) && registration !== zeroHash
  const current = existing && !repairSafe
    ? await client.readContract({ ...existing.member, functionName: 'head', args: [1n] }) : EMPTY_HEAD
  const deviceGrant = (device: Pick<Device, 'publicKey'>) => ({
    profile, material: device.publicKey, scope: safe, start: 0n, height: 0, rights: RIGHTS,
  })
  let pending = initial.pending
  // The batch is atomic, but the two signed calls can be submitted separately.
  // Resume only at the exact empty epoch committed by the journaled stamp.
  const resumeRetired = !!pending && registration === zeroHash && current.writes === 0n && current.digest === zeroHash &&
    current.epoch > 0n && pending.expected === bootstrap.grantStamp(DEVICE, current, deviceGrant(pending.device))
  const head = replacing && !resumeRetired ? { ...EMPTY_HEAD, epoch: current.epoch + 1n } : current
  const activate = async ({ device, expected }: NonNullable<Keys['pending']>) => {
    // The retirement of group 1 took every team key with it.
    const teams = initial.teams?.map(({ key: _, ...team }): Team => ({ ...team, retired: true }))
    const value = { ...browserKeys(initial), ...device, pending: undefined, restoring: undefined, tree: undefined, teams }
    const { state } = await signingState(local, value)
    if (state.registration !== expected) throw new Error('The expected replacement registration is missing.')
    assertUnlocked(db)
    if (!keyOf(db)) throw new Error('Unlock the wallet first.')
    await saveKeys(db, value)
    await core.call('forgetKeys')
    return readFlat(env, local)
  }
  let retire: Hex | undefined
  if (replacing && !resumeRetired) {
    if (!existing) throw new Error('Missing previous owner.')
    const { row } = existing
    if (pending && row.key.material === pending.device.publicKey) return activate(pending)
    if (pending && (pending.registration !== registration || pending.head !== current.digest))
      throw new Error('The device group changed during replacement.')
    if (registration === zeroHash || row.key.material !== initial.publicKey ||
        row.key.scope !== safe || row.key.profile !== profile || row.key.rights !== RIGHTS)
      throw new Error('The old device is no longer authorized.')
    if (!pending) {
      step('Encrypting the replacement device key')
      const device = await newDevice(core)
      pending = { device, registration, invalidate, head: current.digest, expected: bootstrap.grantStamp(DEVICE, head, deviceGrant(device)) }
      assertUnlocked(db)
      if (!keyOf(db)) throw new Error('Unlock the wallet first.')
      await saveKeys(db, { ...browserKeys(initial), pending })
    }
    if (pending.expected !== bootstrap.grantStamp(DEVICE, head, deviceGrant(pending.device)))
      throw new Error('The expected replacement registration changed.')
    step('Authorizing retirement of this device and its one-time trees')
    const intent = { ctx, op: 3, body: hexToBytes(encodeAbiParameters(parseAbiParameters('uint64,uint64,uint64'), [1n, current.epoch, deadline])) }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    const onchain = await client.readContract({ ...existing.member, functionName: 'retireDigest', args: [0n, 1n, deadline] })
    if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the retirement digest.')
    retire = bytesToHex(await recordStatelessThen(
      db, core, { kind: 'flat', signer: 'member', publicKey: initial.manager }, digest,
      { kind: 'flat-retire', chain, detail: safe },
      records => manager.call<Uint8Array>('flatSignRetire', { ...intent, records }),
    ))
  } else if (!resumeRetired && (head.writes !== 0n || head.epoch !== 0n || head.digest !== zeroHash)) {
    throw new Error('The device group was changed or retired. Refusing to restore it.')
  }
  let k = pending ? { ...browserKeys(initial), ...pending.device } : initial
  if (k.holder === 'phone') {
    if (repairSafe && existing!.row.epoch !== 0n) throw new Error('The device group was changed or retired. Refusing to restore it.')
    // A refusal whose Retry-After hasn't passed refuses again before the phone is asked.
    if (relayer && local.testnet) heldRefusal('/flat/setup', true, chain)
    step(PHONE_STEP)
    const asked = await phoneGrant(env, k, owner, safe, await blockTime(client, block), repairSafe ? registration : undefined,
      value => saveKeys(db, value))
    if (repairSafe && hasSafe) return verify()
    deadline = BigInt(asked.granted.deadline)
    k = asked
  }
  step('Granting payment and message rights for this Safe')
  const next = deviceGrant(k as { publicKey: Hex })
  const stamp = bootstrap.grantStamp(DEVICE, head, next)
  if (repairSafe && registration !== stamp) throw new Error('The preexisting grant does not match this wallet.')
  const body = hexToBytes(encodeAbiParameters(
    parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
    [DEVICE, head.digest, head.epoch, head.writes, profile, next.material, safe, next.start, next.height, next.rights, deadline],
  ))
  async function proof(possession: boolean) {
    const intent = { ctx, body, op: possession ? 2 : 1 }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    // During replacement the grant targets the empty post-retirement head.
    if (existing && !repairSafe && !retire) {
      const onchain = await client.readContract({ ...existing.member, functionName: 'editDigest', args: [0n, DEVICE, next, possession, deadline] })
      if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the grant digest.')
    }
    if (k.holder === 'phone') {
      const signed = hexToBytes(k.granted![possession ? 'possession' : 'grant'])
      const publicKey = hexToBytes(possession ? k.publicKey! : k.manager)
      if (await core.call('flatOriginalVerify', { publicKey, digest, proof: signed }) !== true)
        throw new Error('The phone’s saved approval doesn’t hold. Nothing was submitted.')
      return signed
    }
    const { publicKey, manager: root } = k
    const device = deviceKey(k)
    return recordStatelessThen(
      db, core, { kind: 'flat', signer: possession ? 'device' : 'member', publicKey: possession ? publicKey : root }, digest,
      { kind: possession ? 'flat-possession' : 'flat-grant', chain, detail: safe },
      records => possession
        ? core.call<Uint8Array>('flatSignPossession', { ...device, ...intent, records })
        : manager.call<Uint8Array>('flatSignGrant', { ...intent, records }),
    )
  }
  // A refusal whose Retry-After hasn't passed refuses again before any key signs.
  if (relayer && local.testnet) heldRefusal('/flat/setup', true, chain)
  const grant = bytesToHex(await proof(false))
  const possession = bytesToHex(await proof(true))
  if (relayer) {
    step(local.testnet ? 'Requesting the sponsored setup from the relayer' : 'Requesting sponsored setup from the local relayer')
    const hash = await sponsorFlat(relayer, {
      chainId: chain, owner, safe, manager: k.manager, device: k.publicKey!, deadline: String(deadline), grant, possession, retire,
      resumeRetired: resumeRetired || undefined,
    })
    if (hash) {
      // A public RPC can trail the relayer's node by a block or two.
      const receipt = local.testnet
        ? await client.waitForTransactionReceipt({ hash, timeout: 60_000 })
        : await client.getTransactionReceipt({ hash })
      if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.to?.toLowerCase() !== MULTISEND.address.toLowerCase())
        throw new Error('Unexpected sponsored setup receipt.')
      await noteWritten(local, receipt.blockNumber)
      if (retire) {
        const events = parseEventLogs({ abi: OWNER_ABI, eventName: 'GroupRetired', logs: receipt.logs })
        if (!events.some(l => getAddress(l.address) === owner && l.args.group === 1n && l.args.epoch === head.epoch))
          throw new Error('No matching group retirement receipt.')
      }
      if (repairSafe) {
        const created = parseEventLogs({ abi: FACTORY_ABI, eventName: 'ProxyCreation', logs: receipt.logs })
        if (!created.some(l => getAddress(l.address) === SAFE_141.factory && l.args.proxy === safe && l.args.singleton === creation.singleton))
          throw new Error('No matching Safe creation receipt.')
      } else {
        const events = parseEventLogs({ abi: OWNER_ABI, eventName: 'Written', logs: receipt.logs })
        if (!events.some(l => getAddress(l.address) === owner && l.args.row === DEVICE && l.args.stamp === stamp))
          throw new Error('No matching device registration receipt.')
      }
    }
  } else {
    const edit = encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, DEVICE, next, { deadline, proof: grant }, possession, 0n] })
    if (retire) {
      const revoke = encodeFunctionData({ abi: OWNER_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline, proof: retire }, 0n] })
      await sendFlatBatch(local, [
        { to: owner, value: 0n, data: revoke }, { to: owner, value: 0n, data: edit },
      ])
    } else await send(owner, edit)
  }
  if ((await live(local, k)).state.registration !== stamp) throw new Error('The expected device registration is missing.')
  return pending ? activate(pending) : verify()
}

/** Typed recovery words refused: `count` of them, the word at a position, or their checksum. The
 * words themselves are never in it. */
export class WordsError extends Error {
  constructor(readonly reason: 'count' | 'word' | 'checksum', readonly n = 0) {
    super('These aren’t the recovery words of a wallet.')
  }
}

/** What the typed words rule on the network: `absent`, no wallet of theirs yet; `live`, a wallet
 * this browser can pay from once it has a fresh key; `manager`, their key was replaced since;
 * `safe`, the wallet's signers or settings were changed since; `other`, a state this wallet has no
 * safe way on from. */
export type FoundState = 'absent' | 'live' | 'manager' | 'safe' | 'other'
export interface Found { chain: number; owner: Address; safe: Address; words: WordCount; state: FoundState }

type Ruled = Omit<Found, 'chain' | 'words'> & { material?: Hex; registration: Hex; head: { digest: Hex; epoch: bigint; writes: bigint } }

/** The wallet of the manager key `manager` on the network, at one block. */
async function ruledBy(local: Local, manager: Hex): Promise<Ruled> {
  const { client } = local
  const { owner, safe } = await addresses(local, manager)
  const at = { owner, safe, registration: zeroHash as Hex, head: EMPTY_HEAD }
  return whenShown(local, async () => {
    const blockNumber = await shownBlock(local)
    const [ownerCode, safeCode] = await Promise.all([client.getCode({ address: owner, blockNumber }), client.getCode({ address: safe, blockNumber })])
    if (!ownerCode) return { ...at, state: 'absent' }
    try {
      const { member, row } = await readMember(local, owner, manager, blockNumber)
      const head = await client.readContract({ ...member, functionName: 'head', args: [1n] })
      const now = { ...at, registration: row.stamp, material: row.key.material, head }
      const empty = head.digest === zeroHash && head.writes === 0n
      const none = row.stamp === zeroHash && empty && head.epoch === 0n
      if (safeCode) await readSafe(local, safe, owner, blockNumber)
      if (none) return { ...now, state: 'absent' }
      // a payment key as this wallet grants it, or a group retired and granted nothing since
      const granted = row.stamp !== zeroHash && row.key.profile === profile && row.key.scope === safe && row.key.rights === RIGHTS
      const retired = row.stamp === zeroHash && empty && head.epoch > 0n
      return { ...now, state: safeCode && (granted || retired) ? 'live' : 'other' }
    } catch (e) {
      if (e instanceof WalletChangedError) return { ...at, state: e.what }
      if (e instanceof SafeSetupError) return { ...at, state: 'safe' }
      throw e
    }
  })
}

// The seed behind a Found, kept beside it: never on an object a screen holds, shows or logs.
const foundSeeds = new WeakMap<Found, { seed: Uint8Array; derivation: Derivation; manager: Hex }>()

/** Clears the seed of the words typed for `found`. */
export function forgetFound(found: Found) {
  foundSeeds.get(found)?.seed.fill(0)
  foundSeeds.delete(found)
}

/** The wallet that 12 or 24 typed words rule on this network, by both derivations a wallet of this
 * browser can have. Reads only: nothing is written here or on the network. */
export async function findFromWords(env: Env, manager: Core, local: Local, text: string, step = stepNone): Promise<Found> {
  await assertWalletProfile(env.db)
  assertUnlocked(env.db)
  let seed: Uint8Array
  try {
    seed = await manager.call<Uint8Array>('managerSeed', { text })
  } catch (e) {
    const code = /\b(count|word|checksum)(?::(\d+))?$/.exec((e as Error).message)
    if (!code) throw new Error('Couldn’t read these words. Try again.')
    throw new WordsError(code[1] as WordsError['reason'], Number(code[2] ?? 0))
  }
  try {
    step('Looking for your wallet')
    let first: { found: Found; key: { derivation: Derivation; manager: Hex } } | undefined
    for (const path of [EVM, DIRECT] as Derivation[]) {
      const material = bytesToHex(await manager.call<Uint8Array>('openFlatManager', { seed, derivation: path }))
      const { owner, safe, state } = await ruledBy(local, material)
      const found: Found = { chain: local.chain, owner, safe, words: seed.length === 32 ? 24 : 12, state }
      if (!first || state !== 'absent') first = { found, key: { derivation: path, manager: material } }
      if (state !== 'absent') break
    }
    foundSeeds.set(first!.found, { seed: seed.slice(), ...first!.key })
    return first!.found
  } finally {
    seed.fill(0)
  }
}

/** Brings back the reviewed wallet `found` in this browser. Its keys are sealed first, with a fresh
 * payment key; then, where the wallet is on the network, every payment key granted before is retired
 * and the fresh one granted, as a replaced device's is. Where it isn't, the prepared enrollment is
 * returned, for confirmEnrollment. No one-time or payment key is ever made from the words. */
export async function restoreWallet(env: Env, manager: Core, local: Local, found: Found, step = stepNone): Promise<Enrollment | FlatAccount> {
  return await navigator.locks.request(SETTING, { mode: 'exclusive' }, async (): Promise<Enrollment | FlatAccount> => {
    const { db, core } = env
    await assertWalletProfile(db)
    assertUnlocked(db)
    if (!keyOf(db)) throw new Error('Unlock the wallet first.')
    await requireNoPayment(db)
    const secret = foundSeeds.get(found)
    if (!secret || found.chain !== local.chain || (found.state !== 'absent' && found.state !== 'live')) throw new Error('Type your recovery words again.')
    const there = await savedKeys(db)
    if (there && !replaceable(there)) throw new Error('This browser already has a wallet.')
    const now = await ruledBy(local, secret.manager)
    if (now.owner !== found.owner || now.safe !== found.safe || now.state !== found.state) throw new Error('The wallet changed on the network just now. Type your recovery words again.')
    step('Creating and encrypting this browser’s new payment key')
    const device = await newDevice(core)
    // `since` is left out: the wallet may be older than this browser's first look at it
    const base = { manager: secret.manager, managerDerivation: secret.derivation, managerSeed: bytesToHex(secret.seed), chain: local.chain, wordsChecked: true as const }
    const value: Keys = now.state === 'absent' ? { ...base, enrolling: true, ...device } : { ...base, restoring: true, ...freshGrant(local.chain, now, secret.manager, device) }
    assertUnlocked(db)
    if (there) await saveKeys(db, value)
    else await writeOfWallet(db, 'vault', [{ key: SETTING, value }], 'add', '')
    forgetFound(found)
    if (now.state === 'absent') return { chain: local.chain, owner: now.owner, safe: now.safe, device: device.publicKey }
    return enroll(env, manager, local, step)
  })
}

/** The keys' part for a fresh `device` in the place of the payment key on the network, whose public
 * key alone is known: enroll takes it as a replacement already sealed. */
function freshGrant(chain: number, now: Ruled, manager: Hex, device: Device) {
  const stamp = now.registration
  const head = stamp === zeroHash ? now.head : { ...EMPTY_HEAD, epoch: now.head.epoch + 1n }
  const expected = flatBootstrap(chain, now.owner, profile, manager)
    .grantStamp(DEVICE, head, { profile, material: device.publicKey, scope: now.safe, start: 0n, height: 0, rights: RIGHTS })
  return {
    deviceDerivation: EVM as Derivation, publicKey: stamp === zeroHash ? '0x' as Hex : now.material!, seed: '0x' as Hex, keptLeaves: '0x' as Hex,
    pending: { device, registration: stamp, head: now.head.digest, expected },
  }
}

/** The address of a wallet whose restoring stopped midway, read from the keys alone. */
export async function restoringWallet(db: IDBDatabase, local: Local) {
  const k = await stored(db)
  return { chain: k.chain, ...await addresses(local, k.manager).then(({ owner, safe }) => ({ owner, safe })) }
}

/** Finishes a restoring that stopped midway, with the payment key already sealed for it, against the
 * network as it is now: another browser may have restored the wallet meanwhile. */
export function finishRestore(env: Env, manager: Core, local: Local, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const k = await stored(env.db)
    if (k.holder === 'phone' || !k.restoring || !k.pending || k.chain !== local.chain) throw new Error('There is no wallet to finish restoring.')
    const now = await ruledBy(local, k.manager)
    if (now.state !== 'live') throw new WalletChangedError(now.state === 'safe' ? 'safe' : 'manager', 'This wallet was changed on the network since you typed its words.')
    const { device } = k.pending
    if (now.material !== device.publicKey || now.registration === zeroHash) {
      assertUnlocked(env.db)
      await saveKeys(env.db, { ...k, ...freshGrant(local.chain, now, k.manager, device) })
    }
    return enroll(env, manager, local, step)
  })
}

/** For a review: throws, in the review's words, where the phone that holds this wallet's keys would
 * refuse to sign `content`. A wallet that signs in this browser has nothing to check. */
export async function checkPhoneVote(db: IDBDatabase, chain: number, wallet: FlatAccount, content: VoteAsk['content'], site?: string) {
  if (wallet.holder !== 'phone') return
  const k = await stored(db)
  if (k.holder !== 'phone') throw new Error('The Safe or device registration changed. Open the wallet again.')
  phoneVoteRequest(k, { chain, ...wallet }, content, site)
}

/** A vote for the wallet's own Safe, by whoever holds its key: this browser, or the phone, which
 * signs the full `content` and never a hash. */
async function ownVote(env: Env, k: Saved, chain: number, state: FlatAccount, ctx: Uint8Array, message: boolean, payload: Uint8Array,
  content?: VoteAsk['content'], site?: string, cancels?: boolean) {
  if (k.holder !== 'phone') return vote(env, k, chain, state.safe, ctx, message, payload)
  if (!content) throw new Refused('The phone signs only a message it can show.')
  return phoneVote(env, k, { chain, ...state }, content, { ctx, safe: hexToBytes(state.safe), message, payload }, site, cancels)
}

async function vote(env: Env, k: Device, chain: number, safe: Address, ctx: Uint8Array, message: boolean, payload: Uint8Array) {
  const intent = { ctx, safe: hexToBytes(safe), message, payload }
  const digest = await env.core.call<Uint8Array>('flatVoteDigest', intent)
  return recordStatelessThen(
    env.db, env.core, { kind: 'flat', signer: 'device', publicKey: k.publicKey }, digest,
    { kind: message ? 'message' : 'flat-payment', chain, detail: safe },
    records => env.core.call<Uint8Array>('flatSignVote', { ...deviceKey(k), ...intent, records }),
  )
}

export function requireReviewedAccount(reviewed: FlatAccount, actual: FlatAccount) {
  if (reviewed.cosigner || actual.cosigner || actual.safe !== reviewed.safe ||
      actual.owner !== reviewed.owner || actual.registration !== reviewed.registration)
    throw new Error('The Safe or device registration changed. Open the wallet again.')
}

/** Sign a bytes32 EIP-1271 message, checked by the Safe's fallback handler. `asked`: the message as
 * its site asked for it, which a phone needs. */
export async function flatMessage(env: Env, local: Local, hash: Hex, reviewed?: FlatAccount,
  asked?: { site: string; content: Extract<VoteAsk['content'], { method: string }> }) {
  if (!/^0x[0-9a-f]{64}$/i.test(hash)) throw new Error('Expected a 32-byte message hash.')
  const k = await stored(env.db)
  const { state, ctx } = await signingState(local, k)
  if (reviewed) requireReviewedAccount(reviewed, state)
  const { owner, safe } = state
  const signature = contractSignature(owner, await ownVote(env, k, local.chain, state, ctx, true, hexToBytes(hash), asked?.content, asked?.site))
  const magic = await local.client.readContract({ address: safe, abi: MESSAGE_ABI, functionName: 'isValidSignature', args: [hash, signature] })
  if (magic !== '0x1626ba7e') throw new Error('The Safe rejected the message signature.')
  return signature
}

/** A team Safe at one block, and this browser's live payment key for it with its row's context;
 * never at a block before the wallet's last write (shownBlock), which it waits for. */
async function readTeam(local: Local, k: Saved, safe: Address) {
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  if (k.pending) throw new Error('Open the local wallet again to finish device replacement.')
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe: own } = await addresses(local, k.manager)
  if (safe === own) throw new Error('This is the wallet’s own Safe.')
  const { blockNumber, member, plan, read } = await whenShown(local, async () => {
    const blockNumber = await shownBlock(local)
    const [{ member, plan }, read] = await Promise.all([
      readMember(local, owner, k.manager, blockNumber), readTeamSafe(local, safe, owner, blockNumber),
    ])
    return { blockNumber, member, plan, read }
  })
  const state: TeamAccount = { owner, safe, ...read }
  const team = k.teams?.find(t => t.chain === local.chain && t.safe === safe && !t.retired)
  if (!team) return { blockNumber, member, state }
  const row = await local.client.readContract({ ...member, functionName: 'rowAt', args: [BigInt(team.row)] })
  const { key } = row
  if (row.stamp !== team.registration || key.profile !== profile || key.material !== team.key?.publicKey ||
      key.scope !== safe || key.rights !== TEAM_RIGHTS || key.height !== 0) return { blockNumber, member, state, team, row }
  state.registration = team.registration
  return { blockNumber, member, state, team, row, ctx: context(local.chain, owner, plan, BigInt(team.row), row.stamp) }
}

/** A Safe with this wallet's signer among its owners, read on chain: its owners and what each is,
 * its threshold, nonce and balance, and this browser's payment key for it if one is live. */
export async function teamState(env: Env, local: Local, safe: Address) {
  return (await readTeam(local, await stored(env.db), getAddress(safe))).state
}

/** The registration of this browser's payment key for the team Safe `safe` on `chain`, as this
 * browser keeps it, nothing read from the chain; null where it keeps none. */
export async function teamRegistration(db: IDBDatabase, chain: number, safe: Address): Promise<Hex | null> {
  const team = (await stored(db)).teams?.find(t => t.chain === chain && t.safe === getAddress(safe) && !t.retired)
  return team?.registration ?? null
}

/** Grant this browser a payment key for a team Safe: a fresh key, rights TX only, scoped to the
 * Safe, at the next unused row from TEAM_ROW. The key and its expected registration are sealed
 * before the edit is sent, so a lost receipt resumes with the same key. Through the relayer where
 * there is one (POST /flat/grant, sponsored as a setup; on the test networks always), else by a
 * direct local send. */
export function grantTeamKey(env: Env, manager: Core, local: Local, safe: Address, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const { db, core } = env
    const { client, chain, relayer } = local
    if (relayer !== flatRelayUrl()) throw new Error('The configured relayer changed.')
    let k = browserKeys(await stored(db))
    const { state, member, team, row: live, blockNumber } = await readTeam(local, k, getAddress(safe))
    if (state.registration) return state
    if (team && (!team.key || live?.stamp !== zeroHash)) throw new Error('The row of this Safe’s payment key changed.')
    const teams = k.teams ?? []
    const row = team ? BigInt(team.row) : TEAM_ROW + BigInt(teams.length)
    if (!team && (await client.readContract({ ...member, functionName: 'rowAt', args: [row] })).stamp !== zeroHash)
      throw new Error('The next payment key row is in use.')
    await manager.call('openFlatManager', {
      seed: hexToBytes(k.managerSeed), derivation: k.managerDerivation, expected: hexToBytes(k.manager),
    })
    step('Creating and encrypting a payment key for this Safe')
    const key = team?.key ?? await newDevice(core)
    const { owner } = state
    const bootstrap = flatBootstrap(chain, owner, profile, k.manager)
    const head = await client.readContract({ ...member, functionName: 'head', args: [1n] })
    const next = { profile, material: key.publicKey, scope: state.safe, start: 0n, height: 0, rights: TEAM_RIGHTS }
    const entry: Team = { chain, safe: state.safe, row: String(row), registration: bootstrap.grantStamp(row, head, next), key }
    k = { ...k, teams: team ? teams.map(t => t === team ? entry : t) : [...teams, entry] }
    assertUnlocked(db)
    await saveKeys(db, k)
    const deadline = await flatDeadline(client, blockNumber)
    const ctx = context(chain, owner, bootstrap.plan, 0n, bootstrap.stamp)
    const body = hexToBytes(encodeAbiParameters(
      parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
      [row, head.digest, head.epoch, head.writes, profile, next.material, next.scope, next.start, next.height, next.rights, deadline],
    ))
    const proof = async (possession: boolean) => {
      const intent = { ctx, body, op: possession ? 2 : 1 }
      const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
      const onchain = await client.readContract({ ...member, functionName: 'editDigest', args: [0n, row, next, possession, deadline] })
      if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the grant digest.')
      return bytesToHex(await recordStatelessThen(
        db, core, { kind: 'flat', signer: possession ? 'device' : 'member', publicKey: possession ? key.publicKey : k.manager }, digest,
        { kind: possession ? 'flat-possession' : 'flat-grant', chain, detail: state.safe },
        records => possession
          ? core.call<Uint8Array>('flatSignPossession', { ...deviceKey(key), ...intent, records })
          : manager.call<Uint8Array>('flatSignGrant', { ...intent, records }),
      ))
    }
    // A refusal whose Retry-After hasn't passed refuses again before any key signs.
    if (relayer && local.testnet) heldRefusal('/flat/grant', true, chain)
    step('Granting payment rights for this Safe')
    const grant = await proof(false)
    const possession = await proof(true)
    if (relayer) {
      step(local.testnet ? 'Requesting the sponsored grant from the relayer' : 'Requesting the sponsored grant from the local relayer')
      const hash = await grantFlat(relayer, {
        chainId: chain, owner, safe: state.safe, manager: k.manager, row: entry.row, device: key.publicKey,
        deadline: String(deadline), grant, possession,
      })
      if (hash) {
        // A public RPC can trail the relayer's node by a block or two.
        const receipt = local.testnet
          ? await client.waitForTransactionReceipt({ hash, timeout: 60_000 })
          : await client.getTransactionReceipt({ hash })
        if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.to?.toLowerCase() !== MULTISEND.address.toLowerCase())
          throw new Error('Unexpected sponsored grant receipt.')
        await noteWritten(local, receipt.blockNumber)
        const events = parseEventLogs({ abi: OWNER_ABI, eventName: 'Written', logs: receipt.logs })
        if (!events.some(l => getAddress(l.address) === owner && l.args.row === row && l.args.stamp === entry.registration))
          throw new Error('No matching payment key registration receipt.')
      }
    } else await local.send(owner, encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit', args: [0n, row, next, { deadline, proof: grant }, possession, 0n],
    }))
    const granted = (await readTeam(local, await stored(db), state.safe)).state
    if (granted.registration !== entry.registration) throw new Error('The expected payment key registration is missing.')
    return granted
  })
}

type TeamVote = { registration: Hex; signature: Hex }

/** This browser's vote on a team Safe's transaction, with the Safe's payment key in its row's
 * context: a contract signature (v = 0), for the Safe's signatures or a queue's confirmation.
 * Nothing is sent. The Safe accepts it only while its nonce is the transaction's + 1, as during
 * execTransaction (FlatSafeOwner._validate). Sealed before it is returned, by chain, Safe and
 * SafeTx hash: asked again for the same transaction with the same key, it gives the same bytes, so
 * a post whose answer was lost sends them again (johba's nit 4 on #307). */
export function teamVote(env: Env, local: Local, safe: Address, tx: SafeTx) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const { client, chain } = local
    assertUnlocked(env.db)
    const { state, team, ctx } = await readTeam(local, browserKeys(await stored(env.db)), getAddress(safe))
    if (!ctx || !team?.key) throw new Error('This browser has no payment key for this Safe.')
    if (tx.nonce < state.nonce) throw new Error('The Safe nonce changed. Review the transaction again.')
    const refused = teamSelfCall(tx, state.safe)
    if (refused) throw new Refused(refused)
    const payload = encodeForCore(tx)
    const hash = bytesToHex(await env.core.call<Uint8Array>('safeTxHash', { chain, safe: hexToBytes(state.safe), tx: payload }))
    const onchain = await client.readContract({
      address: state.safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [tx.to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, tx.nonce],
    })
    if (hash !== onchain) throw new Error('The Safe disagrees with the transaction hash.')
    const key = `${FLAT_TEAM_VOTE_PREFIX}${chain}:${state.safe}:${hash}`
    const raw = await get<{ key: string; sealed?: Sealed; value?: TeamVote }>(env.db, 'settings', key)
    if (raw) {
      if (!raw.sealed || 'value' in raw) throw new Error('Invalid vote seal.')
      const kept = (await openRecord(env.db, 'settings', raw)).value
      // a key granted again signs anew: the old key's vote no longer counts
      if (kept?.registration === team.registration) return { hash, signature: kept.signature }
    }
    const envelope = await vote(env, team.key, chain, state.safe, ctx, false, payload)
    const signature = contractSignature(state.owner, envelope)
    const value: TeamVote = { registration: team.registration, signature }
    await writeOfWallet(env.db, SETTING, [{ key, value }], 'put', '')
    return { hash, signature }
  })
}

/** This browser's sealed vote on the SafeTx `hash` of `safe` (teamVote), or null where it gave
 * none. Only reads: nothing is signed. */
export async function keptTeamVote(db: IDBDatabase, chain: number, safe: Address, hash: Hex): Promise<Hex | null> {
  const raw = await get<{ key: string; sealed?: Sealed; value?: TeamVote }>(db, 'settings', `${FLAT_TEAM_VOTE_PREFIX}${chain}:${getAddress(safe)}:${hash.toLowerCase()}`)
  if (!raw) return null
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid vote seal.')
  return (await openRecord(db, 'settings', raw)).value?.signature ?? null
}

/** How many times the device group was retired, and the writes since: they only go up. */
type GroupHead = { epoch: string; writes: string }

async function deviceHead(local: Local, owner: Address, blockNumber: bigint): Promise<GroupHead> {
  const { epoch, writes } = await local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'head', args: [1n], blockNumber })
  return { epoch: String(epoch), writes: String(writes) }
}

interface PendingPayment extends Held {
  safe: Address
  chain: number
  registration: Hex
  treeStamp?: Hex
  /** Where the search for the nonce's use starts: the block this approval was signed at, or for a
   * cancellation its original's. */
  block: string
  /** The block this approval was signed at, its registration live. Missing in older records. */
  signed?: string
  /** The device group's head at that block (deviceHead). Missing in older records. */
  head?: GroupHead
  original?: PendingPayment
  /** The transaction that used this nonce, seen before its block was final. */
  included?: Included
  /** The record it is saved in, where that isn't PAYMENT. */
  slot?: typeof SECOND_PAYMENT
}

/** A hint for the next check, which reads the transaction again: a reorganization can take it off
 * the chain, and then the approval is plainly pending again. `winner` is the SafeTx it ran; `status`
 * the outcome it will record once its block is final (missing in older records). */
type Included = { transaction: Hex; block: string; blockHash: Hex; winner: Hex; status?: FlatOutcome['status'] }

function withoutHint(pending: PendingPayment): PendingPayment {
  const { included: _, ...saved } = pending
  return saved
}

const OUTCOME = 'flat-outcome.v1:'
const NOTICES = 'flat-notices.v1:'

function outcomeKey(chain: number, safe: Address, hash: Hex, registration: Hex) {
  return OUTCOME + chain + ':' + safe + ':' + hash + ':' + registration
}

function intentOf(saved: Held & { safe: Address }) {
  return loadIntent(saved.intent, fromService(saved.safeTx), saved.safe)
}

async function archive(db: IDBDatabase, pending: PendingPayment, result: Pick<FlatOutcome, 'status' | 'transaction' | 'winner' | 'refund'>) {
  const saved = withoutHint(pending)
  const { safe, chain, hash, safeTx } = saved
  const summary: FlatOutcome = { ...result, safe, hash: saved.original?.hash ?? hash, nonce: safeTx.nonce }
  if (result.status === 'paid') {
    const payment = paidSummary(intentOf(saved.original ?? saved))
    if (payment) summary.payment = payment
  }
  // Recording first leaves a safe retry if the browser dies before deletion.
  // Never drop a signed payment on the strength of a relay response alone.
  await navigator.locks.request(NOTICES, async () => writeOfWallet(db, SETTING, [
    { key: outcomeKey(chain, safe, hash, saved.registration), value: { saved, summary } },
    { key: OUTCOME + chain + ':' + safe, value: summary },
    ...(isNotice(summary) ? [{
      key: NOTICES + chain + ':' + safe,
      value: [summary, ...(await flatNotices(db, chain, safe)).filter(o => outcomeId(o) !== outcomeId(summary))],
    }] : []),
  ]))
  await remove(db, 'settings', saved.slot ?? PAYMENT)
  return summary
}

export async function lastFlatOutcome(db: IDBDatabase, chain: number, safe: Address) {
  const raw = await get<{ key: string; sealed?: Sealed; value?: FlatOutcome }>(db, 'settings', OUTCOME + chain + ':' + safe)
  if (!raw) return
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid payment history seal.')
  return (await openRecord(db, 'settings', raw)).value
}

/** The outcomes to tell the member of (isNotice) until each is closed, the latest first: a later
 * payment's outcome replaces the last one (lastFlatOutcome), never these. */
export async function flatNotices(db: IDBDatabase, chain: number, safe: Address): Promise<FlatOutcome[]> {
  const raw = await get<{ key: string; sealed?: Sealed; value?: FlatOutcome[] }>(db, 'settings', NOTICES + chain + ':' + safe)
  if (!raw) return []
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid payment history seal.')
  return (await openRecord(db, 'settings', raw)).value ?? []
}

export function closeFlatNotice(db: IDBDatabase, chain: number, safe: Address, outcome: FlatOutcome) {
  return navigator.locks.request(NOTICES, async () => {
    const all = await flatNotices(db, chain, safe)
    const left = all.filter(o => outcomeId(o) !== outcomeId(outcome))
    if (left.length < all.length) await writeStrict(db, 'settings', [{ key: NOTICES + chain + ':' + safe, value: left }])
  })
}

export async function requireNoPayment(db: IDBDatabase) {
  if (await get(db, 'settings', PAYMENT) || await get(db, 'settings', SECOND_PAYMENT)) throw new Error('Check the pending payment first.')
}

const LOCKED_SAVED = 'Winterlock is locked, and a signed payment may be pending. Unlock it with your password and check that payment before you pay again.'

/** Runs `work` on a payment already saved. Where the wallet locks meanwhile, the error never says
 * that nothing was signed (assertUnlocked): the payment stays saved, and may have been sent. */
async function overSaved<T>(db: IDBDatabase, work: () => Promise<T>): Promise<T> {
  try {
    return await work()
  } catch (e) {
    throw e instanceof LockedError && isLocked(db) ? new LockedError(LOCKED_SAVED) : e
  }
}

/** The signed payments whose outcome isn't recorded yet, the lower nonce first: at most two. */
async function savedPayments(db: IDBDatabase, local: Pick<Local, 'chain'>) {
  if (isLocked(db)) throw new LockedError(LOCKED_SAVED)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  const saved: PendingPayment[] = []
  for (const key of [PAYMENT, SECOND_PAYMENT]) {
    const raw = await get<{ key: string; sealed?: Sealed; value?: PendingPayment }>(db, 'settings', key)
    if (!raw) continue
    if (!raw.sealed || 'value' in raw) throw new Error('Invalid pending payment seal.')
    const { value } = await openRecord(db, 'settings', raw)
    if (!value || value.chain !== local.chain) throw new Error('The saved payment belongs to a different chain.')
    saved.push(value)
  }
  return saved.sort((a, b) => Number(BigInt(a.safeTx.nonce) - BigInt(b.safeTx.nonce)))
}

/** Whether a signed payment (readPendingFlat) did what it was signed for, or its cancellation did, in
 * a block this wallet's own RPC showed: done for the member, though the wallet keeps its approval
 * until that block is final, and has it pending again where a reorganization drops the block. Never
 * one that failed, nor one whose nonce another transaction used. */
export const doneInBlock = (p: { included?: { status?: FlatOutcome['status'] } }) => p.included?.status === 'paid' || p.included?.status === 'cancelled'

/** The payments of `safe` done in a block whose outcome isn't recorded yet (doneInBlock), in the
 * shape of their records (archive), for Activity, which checks each on chain again. */
export async function donePayments(db: IDBDatabase, chain: number, safe: Address) {
  return (await savedPayments(db, { chain })).filter(p => p.safe === safe && doneInBlock(p)).map(p => {
    const { transaction, winner, status } = p.included!
    const summary: FlatOutcome = { status: status!, hash: p.original?.hash ?? p.hash, safe, nonce: p.safeTx.nonce, transaction, winner }
    return { saved: withoutHint(p), summary }
  })
}

/** The saved payment to act on: the lowest nonce not seen in a block (an earlier one again, once a
 * reorganization dropped its block), else the last one. Or the one with hash `expected`. */
async function pendingPayment(db: IDBDatabase, local: Local, expected?: Hex) {
  const saved = await savedPayments(db, local)
  return expected ? saved.find(p => p.hash === expected) : saved.find(p => !p.included) ?? saved.at(-1)
}

/** The pending payment (pendingPayment), or the one signed as `expected`, itself or its
 * cancellation; `other`, the second one saved beside it. */
export async function readPendingFlat(env: Env, local: Local, expected?: Hex) {
  const all = await savedPayments(env.db, local)
  const hash = expected ? all.find(p => p.hash === expected || p.original?.hash === expected)?.hash : (await pendingPayment(env.db, local))?.hash
  const saved = all.find(p => p.hash === hash)
  if (!saved) return
  const other = all.find(p => p !== saved)
  // The Safe's nonces go in order: while the earlier one isn't in a block, the later one can't be
  // either, though its own hint is dropped only once it is checked.
  const view = (p: PendingPayment) => pendingView(p === all[0] || all[0].included ? p : withoutHint(p))
  return { ...view(saved), ...(other ? { other: view(other) } : {}) }
}

/** Whether the next payment waits for `pending` (readPendingFlat): until its transaction is in a
 * block, paid or failed, and the Safe's `nonce` is the one after it. Where two are saved it waits
 * for the first to be final: never more than one unconfirmed payment behind a new one. */
export function blocksNext(pending: { nonce: bigint; included?: unknown; other?: unknown }, nonce: bigint) {
  return !pending.included || !!pending.other || nonce !== pending.nonce + 1n
}

/** Two payments are in blocks that aren't final yet: nothing to resolve, only to wait for. */
export class TwoUnconfirmedError extends Error {
  constructor() {
    super('Two payments from this Safe are waiting for the network to confirm them. Send the next one once the first is confirmed, usually within 15 minutes.')
  }
}

/** Refuses a new payment at the Safe's `nonce` while an earlier one blocks it (blocksNext). The
 * earlier one's transaction is read from the chain again, never taken from its saved hint. */
export async function requireNextPayment(env: Env, local: Local, nonce: bigint) {
  const pending = await readPendingFlat(env, local)
  if (!pending) return
  if (pending.included && pending.other?.included) throw new TwoUnconfirmedError()
  const saved = await pendingPayment(env.db, local, pending.hash)
  if (blocksNext(pending, nonce) || !saved?.included || !await recheckIncluded(local, { ...saved, included: saved.included }))
    throw new Error('Check the pending payment first.')
}

function pendingView(saved: PendingPayment) {
  const tx = fromService(saved.safeTx)
  // `to` and `value` are the Safe transaction's. `intent` says what it pays: a token payment's
  // recipient and amount are there.
  return { safe: saved.safe, cosigner: saved.cosigner, receiver: tx.refundReceiver, to: tx.to, value: tx.value, nonce: tx.nonce, hash: saved.hash, total: mostPaid(tx),
    intent: intentOf(saved),
    original: saved.original && { hash: saved.original.hash, to: saved.original.safeTx.to, value: BigInt(saved.original.safeTx.value), intent: intentOf(saved.original) },
    // on chain, waiting for its block to be final
    included: saved.included && { transaction: saved.included.transaction, block: BigInt(saved.included.block), status: saved.included.status } }
}

/** The pending approval again, with `run` as the transaction seen to use its nonce and `status` the
 * outcome it will record, or without any. Its signed bytes stay as they are. */
async function noteIncluded(db: IDBDatabase, pending: PendingPayment, run?: Pick<Execution, 'receipt' | 'safeHash'>, status?: FlatOutcome['status']) {
  const saved = withoutHint(pending)
  const value: PendingPayment = run ? {
    ...saved,
    included: {
      transaction: run.receipt.transactionHash, block: String(run.receipt.blockNumber), blockHash: run.receipt.blockHash, winner: run.safeHash,
      ...(status ? { status } : {}),
    },
  } : saved
  assertUnlocked(db)
  await writeOfWallet(db, SETTING, [{ key: saved.slot ?? PAYMENT, value }])
  return value
}

export const notFound = (e: unknown) =>
  ['TransactionNotFoundError', 'TransactionReceiptNotFoundError', 'BlockNotFoundError'].includes((e as Error)?.name)

/** The transaction the approval's hint names, checked again as at first. Undefined once it left
 * the chain: its block is gone or another. An RPC that still has the block but not the
 * transaction is behind or inconsistent: the hint stays, and the check fails. */
async function recheckIncluded(local: Local, saved: PendingPayment & { included: Included }) {
  const { included } = saved
  const run = await executionOf(local, saved.safe, BigInt(saved.safeTx.nonce), included.transaction)
    .catch(e => { if (notFound(e)) return undefined; throw e })
  if (run?.safeHash === included.winner) return run
  const block = await local.client.getBlock({ blockNumber: BigInt(included.block) })
    .catch(e => { if (notFound(e)) return undefined; throw e })
  if (block?.hash === included.blockHash)
    throw new Error(`The RPC did not return the transaction in block ${included.block}. The approval is still pending. Check again.`)
  return undefined
}

/** Records the outcome once `run`'s block is final, and an earlier payment's outcome is recorded.
 * Until then the approval stays pending with a hint to the transaction, and this returns undefined. */
async function recordFinal(env: Env, local: Local, saved: PendingPayment, run: Pick<Execution, 'receipt' | 'safeHash'>,
  result: Parameters<typeof archive>[2]) {
  const { receipt } = run
  const state = await confirmation(local.client, local.chain, receipt.blockNumber, receipt.blockHash)
  if (state.reorged || await local.client.getChainId() !== local.chain)
    throw new Error('The chain changed during verification. Check again.')
  if (!state.final || (await savedPayments(env.db, local))[0].hash !== saved.hash) {
    await noteIncluded(env.db, saved, run, result.status)
    return
  }
  assertUnlocked(env.db)
  return archive(env.db, saved, result)
}

/** Enrollment, replacement, payment and recovery share this profile's lock.
 * A second tab cannot replace an outstanding signature or its registration.
 * A bare Safe transaction is an ETH payment or a cancellation (bareIntent). */
export async function flatPayment(env: Env, local: Local, intent: FlatIntent | SafeTx, step = stepNone, quote?: FlatQuote, tree?: FlatTree, reviewed?: Hex | FlatAccount, site?: string) {
  await refuseWhilePhoneAsks()
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const { state, approval, signed } = await approvePayment(env, local, intent, step, quote, tree, { reviewed, site })
    return sendApproval(env, local, state, approval, signed, step)
  })
}

/** Keep signed bytes local until the user chooses to send them. Even a
 * simulation would disclose the usable signature to the RPC. */
export async function holdFlatPayment(env: Env, local: Local, intent: FlatIntent | SafeTx, step = stepNone, quote: FlatQuote | undefined, tree: FlatTree) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    if (!tree) throw new Error('Only D6 payments can be held.')
    const { k, approval } = await approvePayment(env, local, intent, step, quote, tree, { hold: true })
    await saveKeys(env.db, { ...browserKeys(k), tree: { ...k.tree!, held: approval } })
  })
}

export async function sendHeldFlatPayment(env: Env, local: Local, reviewed: FlatAccount, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    await requireNoPayment(env.db)
    const k = await stored(env.db)
    const held = k.tree?.held
    const { state, blockNumber } = await signingState(local, k)
    if (!held || !reviewed.tree || held.hash !== reviewed.held?.hash || held.hash !== state.held?.hash ||
        held.url !== local.relayer || held.url !== flatRelayUrl() || reviewed.registration !== state.registration ||
        state.held.value + state.held.total > state.balance) throw new Error('Review the held payment again.')
    await validateTree(local, k, reviewed.tree, state.nonce)
    return sendApproval(env, local, state, held, { block: blockNumber, head: await deviceHead(local, state.owner, blockNumber) }, step)
  })
}

async function validateTree(local: Local, k: Saved, reviewed: FlatTree, nonce: bigint, issuer?: Hex) {
  const { state, blockNumber } = await signingState(local, k)
  const { tree, safe, owner, registration } = state
  const root = flatBootstrap(local.chain, owner, profile, k.manager)
  const row = DEVICE + 1n
  const id = manifest.profiles.d6.id as Hex
  if (!tree || tree.device !== registration || reviewed.device !== registration || tree.material !== reviewed.material ||
      tree.start !== reviewed.start || tree.stamp !== reviewed.stamp || tree.stamp === zeroHash ||
      (issuer && issuer !== bytesToHex(context(local.chain, owner, root.plan, 0n, root.stamp))))
    throw new Error('The D6 issuer or registration changed. Review the current device.')
  if (state.nonce !== nonce || nonce < BigInt(tree.start) || nonce >= BigInt(tree.start + 2))
    throw new Error('The Safe nonce changed or is outside this tree.')
  const member = { address: owner, abi: OWNER_ABI, blockNumber }
  const [active, live] = await Promise.all([
    local.client.readContract({ ...member, functionName: 'active', args: [id] }),
    local.client.readContract({ ...member, functionName: 'rowAt', args: [row] }),
  ])
  const key = live.key
  if (!active || live.stamp !== tree.stamp || key.profile !== id || key.material !== tree.material ||
      key.scope !== safe || key.height !== 2 || key.start !== BigInt(tree.start) || key.rights !== 8)
    throw new Error('The D6 grant is no longer active for this Safe.')
  return context(local.chain, owner, root.plan, row, live.stamp)
}

/** Local direct payments only. The co-signer must already have approved
 * the Safe's own EIP-712 digest. This never changes the Safe owner set. */
export async function reviewFlatRequest(env: Env, local: Local, raw: string) {
  if (local.relayer || flatRelayUrl()) throw new Error('Imported requests require direct local execution.')
  await requireNoPayment(env.db)
  const k = await stored(env.db)
  const { safe } = await addresses(local, k.manager)
  const { payment, approval } = parseFlatRequest(raw, local.chain, safe)
  const { state } = await signingState(local, k, approval?.owner)
  const tx = payment(state.nonce)
  if (k.tree) throw new Error('Imported requests require a device without a D6 tree.')
  if (tx.to === state.owner || tx.value > state.balance) throw new Error('Check the recipient and available funds.')
  const payload = encodeForCore(tx)
  const hash = bytesToHex(await env.core.call<Uint8Array>('safeTxHash', { chain: local.chain, safe: hexToBytes(safe), tx: payload }))
  if (approval) await checkCoApproval(approval, hash)
  return { chain: local.chain, state, hash, tx, approval }
}

export type FlatRequest = Awaited<ReturnType<typeof reviewFlatRequest>>

export function sendFlatRequest(env: Env, local: Local, request: FlatRequest, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const { state, approval, signed } = await approvePayment(env, local, request.tx, step, undefined, undefined,
      { reviewed: request.state.registration, request })
    return sendApproval(env, local, state, approval, signed, step)
  })
}

async function approvePayment(env: Env, local: Local, input: FlatIntent | SafeTx, step: typeof stepNone, quote?: FlatQuote, tree?: FlatTree,
  options: { original?: PendingPayment; reviewed?: Hex | FlatAccount; request?: FlatRequest; hold?: true; site?: string } = {}) {
  const { original, reviewed, request, hold, site } = options
  const co = request?.approval
  if (hold || request) await requireNoPayment(env.db)
  const { client, chain } = local
  const k = await stored(env.db)
  const { state, ctx, blockNumber } = await signingState(local, k, co?.owner)
  const { owner, safe, nonce, balance, registration } = state
  if (!original) await requireNextPayment(env, local, nonce)
  const intent = checkedIntent(chain, state, 'kind' in input ? input : bareIntent(input, safe))
  const cancel = intent.kind === 'cancel'
  if (typeof reviewed === 'object') {
    requireReviewedAccount(reviewed, state)
    if (reviewed.nonce !== nonce || k.tree?.installing || k.tree?.held) throw new Error('Review the current nonce and signing key.')
    await checkIntentTarget(env.db, local, state, intent, quote?.receiver)
  } else if (reviewed && reviewed !== registration) throw new Error('Review the current signing key.')
  if (nonce !== intent.nonce) throw new Error('The Safe nonce changed. Review the payment again.')
  if (original && (!cancel || original.original || original.registration !== registration || original.safe !== safe ||
      BigInt(original.safeTx.nonce) !== nonce || intentOf(original).kind === 'cancel' || original.url !== local.relayer))
    throw new Error('Review the current signed payment before cancelling.')
  if (cancel && (hold || (!tree && !original))) throw new Error('Only a pending payment or a D6 payment nonce can be cancelled.')
  if (!tree && state.tree && nonce < BigInt(state.tree.start + 2))
    throw new Error('Review the D6 payment before signing.')
  if (request && intent.kind !== 'eth') throw new Error('Imported requests are ETH payments.')
  if (local.relayer !== quote?.url || flatRelayUrl() !== quote?.url || (quote && (quote.chain !== chain || quote.safe !== safe || quote.registration !== registration)))
    throw new Error('The relayer or wallet changed. Review the payment again.')
  const base = intentTx(intent, safe)
  const tx = quote ? withFlatRefund(base, quote) : base
  if (quote && mostPaid(tx) !== quote.total) throw new Error('The reviewed refund changed.')
  if (tx.value + mostPaid(tx) > balance) throw new Error('Insufficient local Safe balance.')
  // A token payment's transfer must return true from the Safe, and a call must not revert,
  // before any key signs. Neither check discloses a signature.
  await checkIntentLive(local, state, intent, blockNumber)
  const payload = encodeForCore(tx)
  const hash = bytesToHex(await env.core.call<Uint8Array>('safeTxHash', { chain, safe: hexToBytes(safe), tx: payload }))
  const onchain = await client.readContract({
    address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
    args: [tx.to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, nonce],
  })
  if (quote && hash !== quote.hash) throw new Error('The quoted payment hash does not match the reviewed fields.')
  if (hash !== onchain) throw new Error('The Safe disagrees with the payment hash.')
  if (request) {
    if (k.tree || request.hash !== hash || request.state.owner !== owner || request.state.safe !== safe || request.chain !== chain ||
        request.state.registration !== registration || request.state.cosigner !== co?.owner) throw new Error('Review this payment request again.')
    if (co) await checkCoApproval(co, hash)
  }
  const signed = { block: blockNumber, head: await deviceHead(local, owner, blockNumber) }
  step(k.holder === 'phone' ? PHONE_STEP : 'Signing the payment')
  let envelope: Uint8Array
  if (tree) {
    const placement = { ...tree, safe, height: 2, ctx: await validateTree(local, k, tree, nonce) }
    const leaf = await signFlatTree(env, placement, tx, async (issuer, slot) => {
      if (slot === 1 && !cancel) throw new Error('The second leaf is reserved for cancellation.')
      await validateTree(local, k, tree, nonce, issuer)
    })
    envelope = leaf.data
  } else envelope = await ownVote(env, k, chain, state, ctx, false, payload, tx, site, !!original)
  const signatures = co ? pack([
    { owner, contract: true, data: envelope },
    { owner: co.owner, contract: false, data: hexToBytes(co.signature) },
  ]) : contractSignature(owner, envelope)
  const approval: Held = { cosigner: co?.owner, url: quote?.url, hash, signatures, safeTx: flatTxJson(tx), intent: storeIntent(intent) }
  return { state, k, signed, approval }
}

// The only allowed replacement at a pending nonce is an explicit zero-value
// self-call. The original signed bytes survive even if the cancellation wins.
export async function cancelPendingFlat(env: Env, local: Local, expected: Hex, step = stepNone, quote?: FlatQuote, tree?: FlatTree) {
  await refuseWhilePhoneAsks()
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const saved = await pendingPayment(env.db, local, expected)
    if (!saved) throw new Error('Review the current signed payment before cancelling.')
    const intent: FlatIntent = { kind: 'cancel', nonce: BigInt(saved.safeTx.nonce) }
    const { state, approval, signed } = await approvePayment(env, local, intent, step, quote, tree, { original: saved })
    return sendApproval(env, local, state, approval, signed, step, saved)
  })
}

export function retirePendingFlat(env: Env, manager: Core, local: Local, reviewed: FlatAccount, expected: Hex, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const [saved, second] = await savedPayments(env.db, local)
    // A replacement would end both signatures; its recovery knows one.
    if (!saved || second || saved.hash !== expected || saved.safe !== reviewed.safe || reviewed.nonce !== BigInt(saved.safeTx.nonce) ||
        (await readFlat(env, local)).nonce !== reviewed.nonce) throw new Error('Check the pending receipt before retiring.')
    return enroll(env, manager, local, step, reviewed, expected)
  })
}

function signerRow(saved: PendingPayment, owner: Address) {
  const envelope = blobSignatureOf(saved.signatures, owner, saved.cosigner ? 2 : 1)
  if (!envelope || envelope.length < 32) throw new Error('Missing device approval.')
  return BigInt(toHex(envelope.slice(0, 32)))
}

async function sendApproval(env: Env, local: Local, state: FlatAccount, approval: Held, at: { block: bigint; head: GroupHead },
  step: typeof stepNone, original?: PendingPayment) {
  const { safe, registration } = state
  assertUnlocked(env.db)
  // A cancellation takes its original's record, keeping it inside; a new payment only a free one.
  const slot = original ? original.slot : await get(env.db, 'settings', PAYMENT) ? SECOND_PAYMENT : undefined
  const value: PendingPayment = {
    ...approval, ...(slot ? { slot } : {}), chain: local.chain, safe, registration, treeStamp: state.tree?.stamp, original: original && withoutHint(original),
    block: original?.block ?? String(at.block), signed: String(at.block), head: at.head,
  }
  // Even eth_call would disclose the signed bytes. Seal before simulation.
  await writeOfWallet(env.db, SETTING, [{ key: slot ?? PAYMENT, value }], original ? 'put' : 'add')
  step(PAYMENT_SAVED)
  return overSaved(env.db, () => finishPayment(env, local, step, false, approval.hash))
}

export async function simulatePayment(local: Local, safe: Address, data: Hex) {
  const { client, account, relayer } = local
  const result = await client.call({ to: safe, data, account, gasPrice: relayer ? await client.getGasPrice() : undefined })
  if (result.data !== toHex(1, { size: 32 })) throw new Error('Safe simulation failed.')
}

function checkSuccess(receipt: TransactionReceipt, safe: Address, hash: Hex, payment: bigint) {
  const success = parseEventLogs({ abi: SAFE_ABI, eventName: 'ExecutionSuccess', logs: receipt.logs })
  if (!success.some(log => getAddress(log.address) === safe && log.args.txHash === hash && log.args.payment === payment))
    throw new Error('No matching Safe payment receipt.')
}

function approvedInput(saved: PendingPayment) {
  return execCalldata(fromService(saved.safeTx), saved.signatures)
}

/** Paid, cancelled or failed, by the approval's kind (intentOutcome). */
function outcomeOf(saved: PendingPayment, receipt: TransactionReceipt, success: boolean) {
  return intentOutcome(intentOf(saved), saved.safe, saved.hash, receipt, success)
}

/** Read-only on the network. A permanent refusal still leaves a usable
 * signature. Only a verified nonce consumer or loss of the exact signing
 * registration closes the pending record. A device-row change alone would
 * leave a sibling tree live. Compare each actual signing row. Either must be
 * final on the chain (flat-chain-params.ts) before the record closes; until
 * then this throws FlatWaitingError and the record stays pending. An earlier
 * payment is resolved first: where it left the chain, that is what is said. */
export async function resolveFlatPayment(env: Env, local: Local, expected: Hex, step = stepNone): Promise<FlatOutcome> {
  const pending = await readPendingFlat(env, local, expected)
  if (pending?.other && pending.other.nonce < pending.nonce)
    await resolveFlatPayment(env, local, pending.other.hash, step).catch(async e => {
      // Its own check may have recorded it meanwhile.
      if (!(e instanceof FlatWaitingError) && await readPendingFlat(env, local, pending.other!.hash)) throw e
    })
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => overSaved(env.db, async () => {
    let saved = await pendingPayment(env.db, local, expected)
    if (!saved) throw new Error('Review the pending transaction again.')
    const k = await stored(env.db)
    const { owner, safe } = await addresses(local, k.manager, false)
    if (k.chain !== local.chain || safe !== saved.safe) throw new Error('The saved wallet changed.')
    const { client } = local
    const blockNumber = await client.getBlockNumber()
    const block = await client.getBlock({ blockNumber })
    const { nonce } = await readSafe(local, safe, owner, blockNumber, saved.cosigner)
    const intended = BigInt(saved.safeTx.nonce)
    const backwards = 'The chain moved backwards. The transaction is still pending.'
    // Under its nonce (a reorganization dropped an earlier payment) it can still be retired, once none
    // of its signers counts any more. The device key or the one-time tree counts while its own
    // registration stands: the payment's and its cancellation's are each checked below. A registration
    // the reorganization dropped can be written again, so the group's head has to be as far as at
    // signing: a stamp binds the head it was written at, and the head never returns. A co-signer's
    // signature never ends, and a transaction before this nonce could make it enough: never retired.
    // Records without the head are from versions with one payment: they wait, as before.
    if (blockNumber < BigInt(saved.block) || (nonce < intended && (saved.cosigner || !saved.head || (saved.original && !saved.original.head)))) throw new Error(backwards)
    const unchanged = async () => {
      if ((await client.getBlock({ blockNumber })).hash !== block.hash || await client.getChainId() !== local.chain)
        throw new Error('The chain changed during verification. Check again.')
    }
    // A transaction seen before its block was final is checked again first: it needs no history.
    let run: Execution | undefined
    let left = false
    if (saved.included) {
      step('Checking the included transaction')
      run = await recheckIncluded(local, saved as PendingPayment & { included: Included })
      if (run && nonce <= intended) throw new Error('The RPC answered inconsistently. The approval is still pending. Check again.')
      if (!run) {
        saved = await noteIncluded(env.db, saved)
        left = true
      }
    }
    if (!run && nonce <= intended) {
      step('Checking each signing registration')
      await checkedMember(local, owner, k.manager, blockNumber)
      // A reorganization could restore a registration whose removal isn't final yet.
      const final = await finalBlock(client, local.chain)
      for (const approval of saved.original ? [saved, saved.original] : [saved]) {
        const id = signerRow(approval, owner)
        const stamp = id === DEVICE ? approval.registration : id === DEVICE + 1n ? approval.treeStamp : undefined
        if (!stamp) throw new Error('Missing signing registration. The approval is still pending.')
        const row = (at: bigint) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [id], blockNumber: at })
        if ((await row(blockNumber)).stamp === stamp) throw new Error(left
          ? 'The transaction left the chain in a reorganization. The approval is pending again, and the signed transaction may still execute.'
          : nonce < intended ? backwards : 'The nonce is still open. The signed transaction may execute.')
        // Live where the approval was signed, gone at a final block after it: the removal is final.
        if (final < blockNumber) {
          if (final < BigInt(approval.signed ?? approval.block))
            throw new FlatWaitingError('The signing registration is removed, but not in a final block yet. The approval is still pending. Check again in a few minutes.')
          const then = await row(final).catch(e => {
            if (!isHistoryUnavailable(e)) throw e
            throw new HistoryUnavailableError(`This RPC has no state at the chain's final block ${final}, which confirming the registration's removal needs. The approval is still pending. Check again.`, { cause: e })
          })
          if (then.stamp === stamp)
            throw new FlatWaitingError('The signing registration is removed, but not in a final block yet. The approval is still pending. Check again in a few minutes.')
        }
        // Not registered isn't enough: the reorganization may have dropped the registration itself.
        const { head } = approval
        if (head) {
          const now = await deviceHead(local, owner, final < blockNumber ? final : blockNumber)
          const epochs = BigInt(now.epoch) - BigInt(head.epoch)
          if (epochs < 0n || (epochs === 0n && BigInt(now.writes) < BigInt(head.writes)))
            throw new Error('A reorganization dropped the signing key’s registration, and it may be registered again. The signed transaction may still execute.')
        }
      }
      // Outcomes are recorded in order, the earlier payment's first (recordFinal).
      if ((await savedPayments(env.db, local))[0].hash !== saved.hash)
        throw new FlatWaitingError('The earlier payment’s outcome is not recorded yet. Check again in a few minutes.')
      await unchanged()
      assertUnlocked(env.db)
      return archive(env.db, saved, { status: 'retired' })
    }
    if (!run) {
      step('Finding the transaction that used this nonce')
      // The nonce was open where the approval was signed, after the wallet's contracts existed.
      let floor = 0n
      try { floor = walletFloor(k) } catch {}
      const start = BigInt(saved.block) > floor ? BigInt(saved.block) : floor
      run = await consumedNonce(local, safe, intended, start, blockNumber).catch(async e => {
        // No state that old: this wallet's own transactions are still found by their events.
        if (!(e instanceof HistoryUnavailableError)) throw e
        const own = [saved!.hash, ...(saved!.original ? [saved!.original.hash] : [])]
        const found = await loggedExecution(local, safe, intended, own, start, blockNumber).catch(() => undefined)
        if (!found) throw e
        return found
      })
    }
    const winner = run
    const match = winner.safeHash === saved.hash ? saved : saved.original?.hash === winner.safeHash ? saved.original : undefined
    if (match && approvedInput(match) !== winner.input) throw new Error('The transaction does not match the saved signatures. Check the receipt.')
    await unchanged()
    const outcome = await recordFinal(env, local, saved, winner, {
      status: !match ? 'superseded' : outcomeOf(match, winner.receipt, winner.success),
      winner: winner.safeHash, transaction: winner.receipt.transactionHash, refund: String(winner.refund),
    })
    if (!outcome) throw FlatWaitingError.at(winner.receipt.blockNumber)
    return outcome
  }))
}

/** A retry never signs again. Confirm the original row, nonce and simulation
 * before re-disclosing bytes, even when the relayer has lost its record. */
export async function resumeFlatPayment(env: Env, local: Local, step = stepNone, expected?: Hex): Promise<TransactionReceipt> {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => overSaved(env.db, () => finishPayment(env, local, step, true, expected)))
}

/** The step of a new payment once its signed bytes are saved in this browser, before they are
 * simulated or delivered (lib/submit-strip.ts). */
export const PAYMENT_SAVED = 'Preparing the signed transaction'

/** The step of a payment once the relayer says it has put it on its way, before the wallet has seen
 * it in a block (lib/submit-strip.ts, screens/flat-send.tsx): the relayer's word, for display only. */
export const PAYMENT_SENT = 'Sent, waiting for its block'

async function finishPayment(env: Env, local: Local, step: typeof stepNone, resume: boolean, expected?: Hex) {
  const found = await pendingPayment(env.db, local, expected)
  if (!found) throw new Error('No matching pending payment.')
  let saved = found
  const { safe, hash, signatures, url } = saved
  const { client } = local
  if (url !== local.relayer || url !== flatRelayUrl() || await client.getChainId() !== saved.chain) throw new Error('The relayer or chain changed.')
  const tx = fromService(saved.safeTx)
  const intent = intentOf(saved)
  const data = approvedInput(saved)
  const recover = async (missing: boolean) => {
    const k = await stored(env.db)
    const { state, blockNumber } = await signingState(local, k, saved.cosigner)
    if (state.safe !== safe) throw new Error('The pending payment belongs to another Safe.')
    if (state.nonce > tx.nonce) {
      // A transaction seen earlier needs no history; otherwise search for it.
      const winner = (saved.included && await recheckIncluded(local, saved as PendingPayment & { included: Included })) ||
        await consumedNonce(local, safe, tx.nonce, BigInt(saved.block), blockNumber)
      if (winner.input !== data || winner.safeHash !== hash || !winner.success)
        throw new Error('Another outcome used this nonce. Check the chain without retrying.')
      return { hash: winner.receipt.transactionHash, payment: winner.refund }
    }
    if (!missing) return
    if (state.nonce !== tx.nonce || state.registration !== saved.registration || tx.value + mostPaid(tx) > state.balance ||
        blockNumber < BigInt(saved.block)) throw new Error('The Safe or registration changed. The payment remains pending.')
    if (signerRow(saved, state.owner) === DEVICE + 1n) {
      if (!state.tree || (saved.treeStamp && saved.treeStamp !== state.tree.stamp))
        throw new Error('The saved tree changed. The payment remains pending.')
      await validateTree(local, k, state.tree, tx.nonce)
    }
    if (browserWallet) await checkIntentTarget(env.db, local, state, intent, tx.refundReceiver)
    await checkIntentLive(local, state, intent, blockNumber)
    // The nonce is open: a transaction seen earlier left the chain.
    if (saved.included) saved = await noteIncluded(env.db, saved)
    step('Simulating the saved transaction')
    await simulatePayment(local, safe, data)
    assertUnlocked(env.db)
  }

  if (resume) step('Checking the saved payment')
  let included = !resume || !url ? await recover(true) : undefined
  if (!included) {
    step(url ? `Checking delivery through the ${local.testnet ? '' : 'local '}relayer` : 'Sending the simulated transaction')
    included = url
      ? await deliverFlat({ ...saved, url }, tx, signatures, resume ? recover : undefined, () => step(PAYMENT_SENT))
      : { hash: (await local.send(safe, data)).transactionHash, payment: 0n }
  }
  step(local.testnet ? 'Checking the receipt' : 'Checking the receipt on Anvil')
  // This RPC can be a block behind the node that sent it.
  let receipt: TransactionReceipt
  try {
    receipt = await client.waitForTransactionReceipt({ hash: included.hash, timeout: local.testnet ? 60_000 : 30_000 })
  } catch (e) {
    if (!url || (e as Error)?.name !== 'WaitForTransactionReceiptTimeoutError') throw e
    // The relayer keeps a payment it saw in a block as included, and answers with that transaction
    // when it is handed in again, also where a reorganization dropped it. The nonce says whether
    // the payment ran in another one.
    const found = await recover(false)
    if (!found) throw new Error(`The relayer says this ${saved.original ? 'cancellation' : intent.kind === 'call' ? 'transaction' : 'payment'} went through, but it is not on the chain: a reorganization may have dropped it. ` +
      `The relayer does not send it again. It stays signed and may still execute. Check the receipt in a few minutes${saved.original ? '' : ', or cancel it'}.`, { cause: e })
    included = found
    receipt = await client.getTransactionReceipt({ hash: included.hash })
  }
  const sent = await client.getTransaction({ hash: included.hash })
  if (receipt.status !== 'success' || receipt.transactionHash !== included.hash || sent.to?.toLowerCase() !== safe.toLowerCase() ||
      sent.value !== 0n || sent.input !== data) throw new Error('The transaction does not match the signed payment.')
  checkSuccess(receipt, safe, hash, included.payment)
  const status = outcomeOf(saved, receipt, true)
  // Before its block is final the payment stays pending, with this transaction as a hint
  // (readPendingFlat, included). The receipt is still the answer: the transaction is on chain.
  await recordFinal(env, local, saved, { receipt, safeHash: hash },
    { status, transaction: included.hash, winner: hash, refund: String(included.payment) })
  // The Safe's call succeeded, but the token moved nothing. The nonce is used.
  if (status === 'failed') throw new Error('The token reported no transfer for this payment. Its nonce is used. Check the token before paying again.')
  return receipt
}
