// Flat v1 wallet for a fresh local Safe. A reusable scoped credential can sign
// transactions and messages. The manager grants credentials and retires whole groups.
import {
  type Address, type Hex, type TransactionReceipt, bytesToHex, createWalletClient,
  encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes,
  type Transport, http, isAddressEqual, isHash, keccak256, parseAbi, parseAbiParameters, parseEventLogs, publicActions, toHex,
  zeroAddress, zeroHash,
} from 'viem'
import { hasVerifiedQuorum } from './signing-quorum'
import manifest from '../../../contracts/flat-owner.json'
import { shownName } from './account-networks'
import { assertWalletProfile, browserWallet } from './browser-profile'
import { isMemberCode } from './chain'
import { get, remove, setting, writeStrict } from './db'
import { EVM, SAFE, type Derivation, type ManagerDerivation, derivation } from './derivation'
import { FLAT_DEPLOYER, flatMemberRuntime, flatWallet } from './flat-address'
import { blockTime, flatDeadline } from './flat-deadline'
import { LEAN160_ID, LEAN160_PINS } from './flat-lean160'
import { checkTestnetCode, flatNetworkName, flatRpcUrl, flatTestnets, isFlatTestnet } from './flat-networks'
import {
  type FlatIntent, type StoredIntent, bareIntent, checkIntentLive, checkIntentTarget, checkedIntent, intentOutcome,
  intentTx, loadIntent, paidSummary, storeIntent,
} from './flat-intent'
import { type PhoneKeys, PHONE_STEP, noManager, phoneGrant, phoneVote, phoneVoteRequest } from './flat-phone'
import { signFlatTree } from './flat-tree'
import { EMPTY_HEAD, type Key, flatBootstrap, grantStamps } from './flat-bootstrap'
import { checkCoApproval, parseFlatRequest } from './flat-request'
import { historyFloor, logBlocks } from './flat-chain-params'
import { type Execution, type FlatOutcome, FlatWaitingError, confirmation, executionOf, finalBlock, isNotice, outcomeId, usedNonce } from './flat-receipt'
import { ASKS_AGAIN, type FlatQuote, deliverFlat, flatRelayUrl, flatTxJson, grantFlat, heldRefusal, sponsorFlat, withFlatRefund } from './flat-relay'
import { type Core, Refused, recordStatelessThen } from './keylog'
import { askWords } from './words-ask'
import { HistoryUnavailableError, LongReadError, isHistoryUnavailable, isPrunedHistory, readChainLogs } from './log-range'
import { FLAT_TEAM_VOTE_PREFIX, LockedError, type Sealed, assertUnlocked, isLocked, keyOf, openRecord } from './sealed'
import { MULTISEND, SAFE_ABI, type Call, type SafeTx, blobSignatureOf, contractSignature, encodeForCore, execCalldata, fromService, mostPaid, multiSendData, pack, stripMetadata } from './safe'
import { refuseWhilePhoneAsks } from './signer-exchange'
import { type PaymentType, type VoteAsk, proofHolds } from './signer-request'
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
  'function rowCount() view returns (uint64)',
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

// The manager's key type, and a leanSPHINCS-f payment key's.
const profile = manifest.profiles.leanSphincsF.id as Hex
/** The type of a new wallet's payment keys: its own Safe's and its team Safes'. A wallet keeps the
 * type it was made with. leanSPHINCS:160-v1 is experimental: tested, not proved. */
export const NEW_PAYMENT_KEY: PaymentType = 'leanSphincs160'
// Serialize local profile creation across tabs, including guardian custody.
export const FLAT_VAULT_LOCK = 'flat-owner.v1'
const SETTING = FLAT_VAULT_LOCK
const PAYMENT = 'flat-payment.v1'
/** The record of a second signed payment, beside PAYMENT's: the next one, signed while the earlier
 * one's block isn't final yet (requireNextPayment). A new payment is only ever added to a free
 * record, and each record stays, its bytes unchanged, until its own outcome is final. */
const SECOND_PAYMENT = 'flat-payment.v1:2'
export const DEVICE = 1n << 64n // First row of a group independent of the manager
export const RIGHTS = 8 | 16
// Team Safes' payment keys: rows DEVICE + 2 and up (DEVICE + 1 is the one-time tree's), rights TX only
export const TEAM_ROW = DEVICE + 2n
export const TEAM_RIGHTS = 8
/** Each device that pays has a block of rows in group 1, all laid out alike: its key for the wallet's
 * own Safe, its one-time tree's, then its keys for up to 30 shared Safes. So whatever a lost device
 * holds is found and removed by its block. The rows above are the first block's. */
export const DEVICE_BLOCKS = 16
export const BLOCK_ROWS = 32
export const blockRow = (block: number) => DEVICE + (BigInt(block) << 32n)
/** The block that `row` is in and its place there, or undefined where no payment key can be: the one
 * rule for these rows, as the signer app has it (request/src/lib.rs, device_row). */
export function deviceRow(row: bigint): { block: number; at: number } | undefined {
  const n = row - DEVICE
  const [block, at] = [n >> 32n, n & 0xffff_ffffn]
  return n >= 0n && block < DEVICE_BLOCKS && at < BLOCK_ROWS ? { block: Number(block), at: Number(at) } : undefined
}
/** The words' own payment key, in a group no device is in: the default key that ERC-8499 gives the
 * words, for transactions of the wallet's own Safe. Another wallet with the same words finds the
 * signer by it (FlatOwner.sol, SignerAdded) and can move the Safe. It is no device and is never
 * listed as one, and removing or replacing devices leaves it. Whoever replaces the manager's key has
 * to replace this one in the same transaction: the old words pay with it until then. */
export const WORDS_ROW = 3n << 64n
/** Whether `row` is for a device's key for the wallet's own Safe, which pays and signs messages. */
export const paysOwnSafe = (row: bigint) => deviceRow(row)?.at === 0

interface Device {
  deviceDerivation?: Derivation
  /** The key's type. Missing in a leanSPHINCS-f key's record. */
  type?: 'leanSphincs160'
  /** The key's material, as its row holds it: a leanSPHINCS-f key's public key, or the hash of a
   * leanSPHINCS:160-v1 key's 40-byte public key, which is `key160`. */
  publicKey: Hex
  key160?: Hex
  /** A leanSPHINCS-f key's seed and kept leaves. Of a leanSPHINCS:160-v1 key: its 32 random bytes
   * and its kept nodes. */
  seed: Hex
  keptLeaves: Hex
}

/** The profile a payment key's row names. */
const profileOf = (k: Pick<Device, 'type'>) => k.type === 'leanSphincs160' ? LEAN160_ID : profile
/** The type of a wallet's payment keys: this browser's, or the one key on the phone. */
const typeOf = (k: Saved) => k.type
/** A key type as a record keeps it: none for leanSPHINCS-f. */
const recordType = (type: PaymentType): Device['type'] => type === 'leanSphincs160' ? type : undefined

/** The contracts a record's addresses follow from: this version's shared owner. A record from before
 * it was kept, or of another one, is of a wallet at other addresses, which this version can't use. */
export const WALLET_VERSION = getAddress(manifest.contracts.FlatSafeOwner.address)
/** This browser's wallet was made with another version of the contracts. */
export class OldWalletError extends Error {
  constructor() {
    super('This wallet was made with an earlier test version of Winterlock. This version can’t open it.')
  }
}

export type FlatTree = { material: Hex; stamp: Hex; device: Hex; start: number }
// `intent` is missing only in records from before typed intents: a bare ETH payment or cancel.
type Held = { hash: Hex; safeTx: ReturnType<typeof flatTxJson>; signatures: Hex; url?: string; cosigner?: Address; intent?: StoredIntent }
/** A team Safe's payment key: scoped to `safe`, at `row` of the device's group 1. `registration` is
 * the stamp its grant writes. A device replacement retires group 1: the entry stays, marked
 * retired, without its key, so its row isn't used again. */
type Team = { chain: number; safe: Address; row: string; registration: Hex; key?: Device; retired?: true }

/** The public keys of a wallet's recovery words: its manager's, and their own payment key's material. */
export interface WordsPublic { manager: Hex; payment: Hex }

interface Keys extends Device {
  version: Address
  /** the words this browser last set up or changed, to notice another key in their places */
  words?: WordsPublic
  /** Only a phone's record names a holder (flat-phone.ts, PhoneKeys). */
  holder?: undefined
  // A prepared identity is not yet a wallet. Only explicit confirmation
  // of these addresses can submit or resume the initial enrollment.
  enrolling?: true
  /** `issuer`: the registration of the manager that granted it, the first one or a later one's */
  tree?: FlatTree & { issuer: Hex; held?: Held; installing?: boolean }
  /** the wallet's first manager key, from which its addresses follow; its row 0 says who manages it now */
  manager: Hex
  managerDerivation?: ManagerDerivation
  /** The first words, as their manager key's seed. Missing once this browser forgot them (`forgot`):
   * whoever uses this wallet then types its words for each request the manager signs (openManager). */
  managerSeed?: Hex
  forgot?: true
  /** The person has written down the recovery words and checked them. Only then this browser may
   * forget them: until that, it has the only copy. */
  wordsChecked?: true
  chain: number
  /** A final block of the chain when these keys were made (finalBlock), so before the owner and
   * the Safe they derive could exist: where reads of their history start. Missing in profiles made
   * before it was recorded: the chain's deployment block stands in (walletFloor). */
  since?: string
  pending?: { device: Device; registration: Hex; head: Hex; expected: Hex; invalidate?: Hex }
  /** One payment key per team Safe, in the order granted. */
  teams?: Team[]
}

/** A browser that joined a wallet whose words it doesn't have (flat-device-join.ts): its own payment key
 * alone, in its own block of rows, which whoever has the words granted. */
export interface JoinedKeys extends Device {
  version: Address
  holder?: undefined
  joined: true
  /** It answered the wallet's code, and its key isn't seen on chain yet. */
  enrolling?: true
  /** that code, this browser's answer, and the registration it becomes */
  asked?: { code: string; answer: string; registration: Hex }
  block: number
  manager: Hex
  chain: number
  /** Never known here: the wallet's history is older than this record. */
  since?: undefined
  managerSeed?: undefined
  tree?: undefined
  pending?: undefined
  teams?: undefined
}

/** This wallet's record: the keys in this browser, all or its payment key alone, or public keys of
 * an offline phone. */
type Saved = Keys | JoinedKeys | PhoneKeys

/** Why a browser that joined a wallet can't do what the words' key signs. */
export const NO_WORDS = 'This browser can pay from your wallet, but doesn’t have its words. Do this where your words are.'

/** The keys of a wallet that signs in this browser, its manager's too. */
export function browserKeys(k: Saved): Keys {
  if (k.holder === 'phone') throw new Refused('This wallet’s keys are on the phone. It can’t do this yet.')
  if ('joined' in k) throw new Refused(NO_WORDS)
  return k
}

/** The row of this record's payment key for the wallet's own Safe. */
const ownRow = (k: Saved) => 'joined' in k ? blockRow(k.block) : DEVICE

export type Env = { db: IDBDatabase; core: Core }

export interface FlatAccount {
  verifiedQuorum?: boolean
  /** the offline phone holds the keys */
  holder?: 'phone'
  /** the type of its payment key; missing for leanSPHINCS-f */
  keyType?: 'leanSphincs160'
  /** the row of its payment key, where that isn't the first device's */
  row?: bigint
  /** this browser joined it, without its words (flat-device-join.ts) */
  joined?: true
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
  /** that key's row */
  row?: bigint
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
  const account: Address = zeroAddress
  const send = async (_to: Address, _data: Hex, _value = 0n): Promise<TransactionReceipt> => {
    throw new Error('Direct sends are disabled on the test networks.')
  }
  return { chain, client, account, send, relayer, testnet: true }
}

/** `own`: the connection of a management flow run for the person's own account (lib/own-manage.ts):
 * no relayer is asked, and `send` hands the call out in place of sending it. 'check': the flow
 * signs nothing new. */
export type Local = Awaited<ReturnType<typeof connectFlat>> & { own?: 'send' | 'check' }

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

/** The wallet of `manager`, once the shared contracts that it needs are found as pinned. */
export async function addresses(local: Local, manager: Hex, requireBootstrap = true) {
  await checkContracts(local, requireBootstrap)
  // Local Safe builds include their own compiler metadata in CREATE2.
  const code = await local.client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
  return flatWallet(manager, code)
}

/** The shared contracts of a wallet are on this network as pinned. */
async function checkContracts(local: Local, requireBootstrap = true) {
  const { client } = local
  if (await client.getChainId() !== local.chain) throw new Error('The active chain changed.')
  if (local.testnet) {
    // Every shared flat contract and Safe's canonical release, with the chain id, in one call.
    return checkTestnetCode(client, local.chain)
  }
  const contracts = manifest.contracts
  await Promise.all([
    checkedCode(local, FLAT_DEPLOYER, manifest.deployerRuntimeKeccak256),
    ...[contracts.FlatSafeOwner, ...(requireBootstrap ? [contracts.LeanSphincsProfile, contracts.LeanSphincsFVerifier] : [])]
      .map(c => checkedCode(local, getAddress(c.address), c.runtimeKeccak256)),
    ...(requireBootstrap ? LEAN160_PINS.map(p => checkedCode(local, p.address, p.codeHash)) : []),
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
}

const incomplete = () => new Error('The saved keys are incomplete. Nothing was signed.')
/** A browser's record without its device key: only a replacement, which the manager signs, goes on. */
const lacksDevice = (k: Saved) => k.holder !== 'phone' && !k.pending && !(k.seed && k.keptLeaves)

export async function savedKeys(db: IDBDatabase) {
  const raw = await get<{ key: string; sealed?: Sealed; value?: Saved }>(db, 'settings', SETTING)
  if (!raw) return
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid local device seal.')
  const { value } = await openRecord(db, 'settings', raw)
  if (!value) throw new Error('Missing local device keys.')
  if (value.version !== WALLET_VERSION) throw new OldWalletError()
  const { managerSeed, forgot, seed, keptLeaves } = value as Partial<Keys>
  // A missing seed never makes a phone's wallet or a joined browser's: each says what it is. Neither
  // has the manager's, and a phone's has none.
  if ('joined' in value) {
    if (value.joined !== true || value.holder !== undefined || managerSeed || forgot || !seed || !keptLeaves || deviceRow(blockRow(value.block))?.at !== 0) throw incomplete()
  } else if (value.holder === undefined ? !managerSeed === !forgot : value.holder !== 'phone' || managerSeed || forgot || seed || keptLeaves) throw incomplete()
  return value
}

/** The record without its words: a request the manager signs then asks for them (openManager). */
const withoutWords = ({ managerSeed: _, ...k }: Keys): Keys => ({ ...k, forgot: true })

/** Forgets this browser's words, which a change of words replaced by those of `words`. A phone's
 * wallet has none, and a joined browser knows nothing of them. */
export async function wordsChanged(db: IDBDatabase, words: WordsPublic) {
  const k = await savedKeys(db)
  if (!k || 'joined' in k) return
  await writeStrict(db, 'settings', [{ key: SETTING, value: { ...(k.holder === 'phone' || k.forgot ? k : withoutWords(k)), words } }])
}

/** Keeps, sealed, that the person has checked the words they wrote down. A setup needs its words
 * until the wallet is on the network (confirmEnrollment); a wallet that is made forgets them now. */
export function markWordsChecked(db: IDBDatabase) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const k = browserKeys(await stored(db))
    if (k.wordsChecked) return
    const value: Keys = { ...k, wordsChecked: true }
    await writeStrict(db, 'settings', [{ key: SETTING, value: k.enrolling || k.forgot ? value : withoutWords(value) }])
  })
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

function deviceKey160(k: Device) {
  if (!k.key160) throw incomplete()
  return { entropy: hexToBytes(k.seed), publicKey: hexToBytes(k.key160), keptNodes: hexToBytes(k.keptLeaves) }
}

/** What an edit that writes `key` at `row` signs, for the grant and for the key's own proof. */
export const editBody = (row: bigint, head: typeof EMPTY_HEAD, key: Key, deadline: bigint) => hexToBytes(encodeAbiParameters(
  parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
  [row, head.digest, head.epoch, head.writes, key.profile, key.material, key.scope, key.start, key.height, key.rights, deadline],
))

/** A payment key's proof that it holds the key of its grant, by the key's type. */
export function possess(core: Core, k: Device, intent: { ctx: Uint8Array; op: number; body: Uint8Array }, records: Uint8Array) {
  return k.type === 'leanSphincs160'
    ? core.call<Uint8Array>('flatL160Possession', { ...deviceKey160(k), ...intent, records })
    : core.call<Uint8Array>('flatSignPossession', { ...deviceKey(k), ...intent, records })
}

export function context(chain: number, owner: Address, plan: Hex, row: bigint, stamp: Hex) {
  return hexToBytes(encodeAbiParameters(parseAbiParameters('uint64,address,bytes32,uint128,bytes32'), [BigInt(chain), owner, plan, row, stamp]))
}

/** Who manages a member now, and what its grants are signed in: its first manager until its recovery
 * words are changed. */
export interface Root {
  manager: Hex
  plan: Hex
  stamp: Hex
  /** the registration that its grant gives a key */
  grantStamp: ReturnType<typeof grantStamps>
}

/** The member of the first manager `manager` at one block, who manages it now, and its payment key at
 * `own`. `allowed`: whether that key's type still is, which its row doesn't show. A member that a
 * guardian recovered has another plan, and is refused. */
export async function readMember(local: Local, owner: Address, manager: Hex, blockNumber: bigint, own = DEVICE) {
  const { client, chain } = local
  await checkedMember(local, owner, manager, blockNumber)
  const member = { address: owner, abi: OWNER_ABI, blockNumber }
  const [plan, active, root, row] = await Promise.all([
    client.readContract({ ...member, functionName: 'planHash' }),
    client.readContract({ ...member, functionName: 'active', args: [profile] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [0n] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [own] }),
  ])
  const bootstrap = flatBootstrap(chain, owner, profile, manager)
  if (!active || plan !== bootstrap.plan || root.stamp === zeroHash || root.key.profile !== profile || root.key.rights !== 3 ||
      root.key.scope !== zeroAddress) throw new Error('The flat manager or verifier changed.')
  const allowed = row.stamp === zeroHash || row.key.profile === profile ||
    await client.readContract({ ...member, functionName: 'active', args: [row.key.profile] })
  const now: Root = { manager: root.key.material, plan, stamp: root.stamp, grantStamp: grantStamps(chain, owner, plan, root.stamp, profile) }
  return { member, row, plan, allowed, root: now }
}

/** Opens the key that manages the wallet now, for one request, and gives the seed of its words: from
 * this browser's record, or typed by the user where that has none, or only replaced ones. */
export async function openManager(db: IDBDatabase, manager: Core, k: Keys, root: Pick<Root, 'manager'>): Promise<Uint8Array> {
  if (!k.managerSeed || root.manager !== k.manager) return askWords(db, manager, root.manager, !k.managerSeed)
  const seed = hexToBytes(k.managerSeed)
  await manager.call('openFlatManager', { seed, derivation: k.managerDerivation, expected: hexToBytes(root.manager) })
  return seed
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
      threshold !== BigInt(expected.length)) throw new Error('The Safe owner or threshold changed.')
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

/** A Safe as Adding a Safe reads it, at `at`, else the latest block, before any key is made: why the wallet
 * doesn't sign for it (`refused`, checkSafeSetup's SafeSetupError reason: lib/safe-settings.ts,
 * SetupRefusal), else its owners, each classified (a label: a Winterlock signer is recognised by
 * its code alone), its threshold, and whether `owner` is one of them. An address with no Safe, or
 * one that doesn't answer as a Safe does, throws. */
export async function readJoin(local: Local, safe: Address, owner: Address, at?: bigint): Promise<{ refused?: SetupRefusal; owners?: TeamOwner[]; threshold?: number; signer: boolean }> {
  const { client } = local
  const blockNumber = at ?? await client.getBlockNumber()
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

/** This record's payment key isn't the one in its place on chain: it was removed or replaced, or its
 * type isn't allowed any more. */
export class RemovedKeyError extends Error {
  constructor(readonly chain: number, readonly safe: Address, readonly joined: boolean) {
    super('This device is no longer authorized for this Safe.')
  }
}

/** `shown`: a further check at the same block, which may find that the endpoint trails (NotShownError). */
async function live(local: Local, k: Saved, cosigner?: Address, shown?: (stamp: Hex, blockNumber: bigint) => Promise<void>) {
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe } = await addresses(local, k.manager)
  // The contracts exist, so a block without them is one the endpoint's node hadn't seen yet.
  const { blockNumber, row, plan, wallet, allowed } = await whenShown(local, async () => {
    const blockNumber = await local.client.getBlockNumber()
    const [{ row, plan, allowed }, wallet] = await Promise.all([
      readMember(local, owner, k.manager, blockNumber, ownRow(k)), readSafe(local, safe, owner, blockNumber, cosigner),
    ])
    await shown?.(row.stamp, blockNumber)
    return { blockNumber, row, plan, wallet, allowed }
  })
  const state: FlatAccount = { owner, safe, ...wallet, registration: row.stamp }
  if (cosigner) state.cosigner = cosigner
  if (k.holder) state.holder = k.holder
  if ('joined' in k) state.joined = true
  if (typeOf(k)) state.keyType = typeOf(k)
  if (ownRow(k) !== DEVICE) state.row = ownRow(k)
  return { blockNumber, state, row, allowed, ctx: context(local.chain, owner, plan, ownRow(k), row.stamp) }
}

export async function signingState(local: Local, k: Saved, cosigner?: Address) {
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  return registrationState(local, k, cosigner)
}

async function registrationState(local: Local, k: Saved, cosigner?: Address) {
  if (k.pending) throw new Error('Open the local wallet again to finish device replacement.')
  const { blockNumber, row, state, ctx, allowed } = await live(local, k, cosigner)
  // Ending a key type ends its keys and leaves their rows as they were.
  if (!allowed || row.stamp === zeroHash || row.key.profile !== profileOf({ type: typeOf(k) }) || row.key.material !== k.publicKey ||
      row.key.rights !== RIGHTS || row.key.scope !== state.safe)
    throw new RemovedKeyError(local.chain, state.safe, 'joined' in k)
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
const HISTORY_ABI = parseAbi([
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'event Configured(bytes32 indexed id, bool enabled)',
  'event Written(uint128 indexed row, bytes32 indexed stamp, Key key)',
])
/** The most eth_getLogs requests one read spends catching up an owner's history. */
const CONFIGURED_REQUESTS = 100
type Configuration = { id: Hex; enabled: boolean }
/** A key's registration and its block. */
type Written = { stamp: Hex; block: string }
type OwnerEvent = Configuration | Written
/** `events`: the Configured ones. `written` is missing, and later incomplete, in a record from before
 * registrations were kept: it has those since. */
type KeptHistory = { to: string; hash: Hex; events: Configuration[]; written?: Written[] }

const configured = (e: OwnerEvent): e is Configuration => 'id' in e
const written = (e: OwnerEvent): e is Written => 'stamp' in e

/** The owner's Configured events from the wallet's first block to `blockNumber`, in order. */
export async function flatConfigurations(...args: Parameters<typeof ownerHistory>): Promise<Configuration[]> {
  return (await ownerHistory(...args)).filter(configured)
}

/** The block of each registration, by its stamp, as far as the owner's history has been read. */
export async function registrationBlocks(...args: Parameters<typeof ownerHistory>): Promise<Map<Hex, bigint>> {
  const [db, { chain }, , owner] = args
  const events: OwnerEvent[] = await ownerHistory(...args)
    .catch(async () => (await setting<KeptHistory>(db, CONFIGURED + chain + ':' + owner))?.written ?? [])
  return new Map(events.filter(written).map(e => [e.stamp, BigInt(e.block)]))
}

/** The owner's events from the wallet's first block to `blockNumber`, each kind in order. The part
 * that is final is kept, sealed, so that a later read starts where this one ended. A long gap is
 * caught up over several reads, and refused until then. */
async function ownerHistory(db: IDBDatabase, local: Pick<Local, 'chain' | 'client'>, k: Pick<Keys, 'chain' | 'since'>,
  owner: Address, blockNumber: bigint): Promise<OwnerEvent[]> {
  const { client, chain } = local
  const key = CONFIGURED + chain + ':' + owner
  let kept = await setting<KeptHistory>(db, key)
  // Another chain under the same id (a restarted Anvil) or a deep reorganization: read it all again.
  if (kept && (await client.getBlock({ blockNumber: BigInt(kept.to) }).catch(() => undefined))?.hash !== kept.hash) kept = undefined
  const floor = walletFloor(k)
  const start = kept ? BigInt(kept.to) + 1n : floor
  const head = await finalBlock(client, chain)
  const final = head < blockNumber ? head : blockNumber
  const read = async (fromBlock: bigint, toBlock: bigint) => (await readChainLogs(chain, range => client.getContractEvents({
    address: owner, abi: HISTORY_ABI, strict: true, ...range,
  }), { fromBlock, toBlock, floor, maxRequests: CONFIGURED_REQUESTS })).map((e): OwnerEvent => e.eventName === 'Configured'
    ? { id: e.args.id, enabled: e.args.enabled } : { stamp: e.args.stamp, block: String(e.blockNumber) })
  let events: OwnerEvent[] = [...kept?.events ?? [], ...kept?.written ?? []]
  if (start <= final) {
    const step = BigInt(CONFIGURED_REQUESTS) * logBlocks(chain)
    const to = start + step - 1n < final ? start + step - 1n : final
    events = [...events, ...await read(start, to)]
    const { hash } = await client.getBlock({ blockNumber: to })
    await writeStrict(db, 'settings', [{ key, value: { to: String(to), hash, events: events.filter(configured), written: events.filter(written) } satisfies KeptHistory }])
    if (to < final) throw new LongReadError(`The owner's history is read up to block ${to} of ${final}.`)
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
    // A member allows two key types from its creation, the manager's and leanSPHINCS:160-v1.
    // Conservative beyond that: any additional configuration needs a new check.
    if (events.length === 2 && [profile, LEAN160_ID].every((id, i) => events[i].enabled && events[i].id === id)) {
      // readSafe and readMember checked the one-owner Safe, threshold, modules
      // and pinned leanSPHINCS implementation at this block. addresses checked the pinned code of
      // both key types.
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
export function setupFlat(env: Env, manager: Core, local: Local, step = stepNone, type: PaymentType = NEW_PAYMENT_KEY) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => enroll(env, manager, local, step, undefined, undefined, undefined, type))
}

/** Retire all siblings before installing a device in the next epoch. Persist
 * the fresh secret and expected stamp first so a lost receipt is recoverable. */
export function replaceFlatDevice(env: Env, manager: Core, local: Local, reviewed: FlatAccount, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => enroll(env, manager, local, step, reviewed))
}

export async function newDevice(core: Core, type?: Device['type']): Promise<Device> {
  const seed = crypto.getRandomValues(new Uint8Array(32))
  if (type === 'leanSphincs160') {
    const made = await core.call<{ publicKey: Uint8Array; material: Uint8Array; keptNodes: Uint8Array }>('flatL160Key', { entropy: seed })
    // The key itself has one fixed path from its bytes (the core's binding). `deviceDerivation`
    // is for what else is made of them: a one-time tree's keys (flat-tree.ts), as for a leanSPHINCS-f key.
    return {
      type, deviceDerivation: EVM, publicKey: bytesToHex(made.material), key160: bytesToHex(made.publicKey), seed: bytesToHex(seed),
      keptLeaves: bytesToHex(made.keptNodes),
    }
  }
  const device = await core.call<{ publicKey: Uint8Array; keptLeaves: Uint8Array }>('newDeviceKey', { seed, derivation: EVM })
  return { deviceDerivation: EVM, publicKey: bytesToHex(device.publicKey), seed: bytesToHex(seed), keptLeaves: bytesToHex(device.keptLeaves) }
}

async function createKeys({ db, core }: Env, manager: Core, local: Local, step: typeof stepNone, review = false, type: PaymentType = NEW_PAYMENT_KEY) {
  const { chain } = local
  // Before the record keeps this network: one without the contracts would refuse the setup each
  // time, and the record would be in the way of any other.
  await checkContracts(local)
  step('Creating and encrypting the manager and device keys')
  // Read before the keys exist: no contract of theirs can be in a block at or under it.
  const since = String(await finalBlock(local.client, chain))
  const managerSeed = crypto.getRandomValues(new Uint8Array(16))
  const material = await manager.call<Uint8Array>('openFlatManager', { seed: managerSeed, derivation: SAFE })
  const value: Keys = {
    version: WALLET_VERSION,
    ...(review ? { enrolling: true as const } : {}),
    manager: bytesToHex(material), managerDerivation: SAFE, managerSeed: bytesToHex(managerSeed), chain, since,
    ...await newDevice(core, recordType(type)),
  }
  await writeStrict(db, 'settings', [{ key: SETTING, value }], 'add')
  return stored(db)
}

/** What a setup's review names: this browser's device key, or the manager of the phone that keeps
 * the keys. */
export type Enrollment = { chain: number; owner: Address; safe: Address; device?: Hex; phone?: Hex }

const reviewedKey = (k: Saved) => k.holder === 'phone' ? { phone: k.manager } : { device: k.publicKey }
const isReviewed = (k: Saved, { chain, device, phone }: Enrollment) =>
  !!k.enrolling && !('joined' in k) && k.chain === chain && (k.holder === 'phone' ? k.manager === phone : k.publicKey === device)

/** Prepare keys under the same lock as enrollment, without any chain write.
 * A reload always reviews the same sealed identity, even after a lost reply. */
export async function prepareEnrollment(env: Env, manager: Core, local: Local, step = stepNone, type: PaymentType = NEW_PAYMENT_KEY): Promise<Enrollment> {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    await assertWalletProfile(env.db)
    assertUnlocked(env.db)
    if (!keyOf(env.db)) throw new Error('Unlock the wallet first.')
    await requireNoPayment(env.db)
    const keys = await savedKeys(env.db) ?? await createKeys(env, manager, local, step, true, type)
    if ('joined' in keys || !keys.enrolling || keys.chain !== local.chain || keys.pending || keys.tree)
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

/** The type of the key that a phone's wallet has on chain, or `otherwise` while it has none. The
 * phone keeps a key for each type apart, so a request has to name the type of the key it made then. */
async function phoneKeyType({ client }: Local, owner: Address, otherwise: Device['type']): Promise<Device['type']> {
  if (!await client.getCode({ address: owner })) return otherwise
  const { stamp, key } = await client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [DEVICE] })
  return stamp === zeroHash ? otherwise : key.profile === LEAN160_ID ? 'leanSphincs160' : undefined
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

/** The phone's record of a confirmed review: a new one, or the one kept from an earlier try, whose
 * key type may have changed since. Another browser with the same phone can have finished the setup
 * with a key of the other type: this one then asks for that key, and what it kept of its own
 * request, or of the reply to it, is no use any more. That grant can't land: the row is taken. */
async function savePhone({ db }: Env, local: Local, review: Enrollment, chosen: PaymentType) {
  const { owner, safe, phone } = review
  const { client, chain } = local
  const saved = await savedKeys(db)
  if (saved) {
    if (saved.holder !== 'phone' || !isReviewed(saved, review)) throw new Error('The reviewed enrollment changed.')
    const type = await phoneKeyType(local, owner, saved.type)
    if (type === saved.type) return
    const { type: _type, asked: _asked, granted: _granted, publicKey: _publicKey, ...rest } = saved
    return writeStrict(db, 'settings', [{ key: SETTING, value: { ...rest, ...(type ? { type } : {}) } satisfies PhoneKeys }])
  }
  await requireNewWallet(db)
  const type = await phoneKeyType(local, owner, recordType(chosen))
  await checkContracts(local)
  const since = String(await finalBlock(client, chain))
  // Set up before, perhaps with another browser: the wallet's history is older than this record.
  const codes = await Promise.all([owner, safe].map(address => client.getCode({ address })))
  const value: PhoneKeys = {
    version: WALLET_VERSION, holder: 'phone', enrolling: true, manager: phone!, chain, ...(type ? { type } : {}), ...(codes.some(Boolean) ? {} : { since }),
  }
  await writeStrict(db, 'settings', [{ key: SETTING, value }], 'add')
}

/** `type`: the type of the phone's payment key, for a wallet whose keys are on the phone and
 * which has no key yet. A browser's key has the type its review was prepared with. */
export async function confirmEnrollment(env: Env, manager: Core, local: Local, review: Enrollment, step = stepNone, type: PaymentType = NEW_PAYMENT_KEY) {
  await refuseWhilePhoneAsks()
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    await assertWalletProfile(env.db)
    await requireNoPayment(env.db)
    if (review.phone) await savePhone(env, local, review, type)
    const state = await enroll(env, review.phone ? noManager : manager, local, step, undefined, undefined, review)
    const keys = await stored(env.db)
    if (!isReviewed(keys, review)) throw new Error('The reviewed enrollment changed.')
    delete keys.enrolling
    if (keys.holder === 'phone') {
      delete keys.asked
      delete keys.granted
    }
    // The chain shows the wallet: from here only its owner's paper has the words, if they checked it.
    const value = keys.holder !== 'phone' && !('joined' in keys) && keys.wordsChecked ? withoutWords(keys) : keys
    await writeStrict(env.db, 'settings', [{ key: SETTING, value }])
    return state
  })
}

async function enroll(env: Env, manager: Core, local: Local, step: typeof stepNone, reviewed?: FlatAccount, invalidate?: Hex, enrollment?: Enrollment,
  type?: PaymentType) {
  const { db, core } = env
  const { client, chain, send } = local
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  if (await get(db, 'settings', 'flat-phone.v1')) throw new Error('Use a separate Android Signer profile.')
  if (await get(db, 'settings', 'flat-guardian.v1')) throw new Error('Keep the guardian in a separate vault.')
  let keys = await savedKeys(db)
  // `opened`: the manager key of this browser's record is open
  let opened = false
  if (enrollment) {
    if (!keys || keys.pending || keys.tree || !isReviewed(keys, enrollment))
      throw new Error('The reviewed enrollment changed.')
  } else if (keys?.enrolling) throw new Error('Confirm the wallet setup first.')
  if (!keys) {
    if (reviewed) throw new Error('Open your local wallet first.')
    keys = await createKeys(env, manager, local, step, false, type)
    opened = true
  } else {
    if (keys.chain !== chain) throw new Error('This test profile belongs to a different local chain.')
    if (!enrollment || 'joined' in keys) browserKeys(keys)
    // before anything is deployed for it
    if (keys.holder !== 'phone' && !('joined' in keys) && keys.managerSeed) {
      await openManager(db, manager, keys, keys)
      opened = true
    }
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
    const block = await client.getBlockNumber()
    if (ownerCode) await readMember(local, owner, initial.manager, block)
    if (safeCode) await readSafe(local, safe, owner, block)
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
  // as the edit. Validate every part that exists before signing anything.
  const block = await client.getBlockNumber()
  const existing = ownerCode || !relayer ? await readMember(local, owner, initial.manager, block) : undefined
  const hasSafe = !!safeCode || !relayer
  if (hasSafe) await readSafe(local, safe, owner, block)
  const registration = existing?.row.stamp ?? zeroHash
  if (reviewed && (reviewed.owner !== owner || reviewed.safe !== safe || reviewed.registration !== registration))
    throw new Error('The device registration changed. Open the wallet again.')
  const verify = async () => (await registrationState(local, await stored(db))).state
  // A phone set up before, perhaps with another browser, answers with the key it made then.
  const unread = initial.holder === 'phone' && !initial.publicKey
  // The words' own key is granted beside the device's, by a call of its own: whoever sees both can
  // send the device's alone, and then the words' row is still as it was made.
  const wordsHead = existing && await client.readContract({ ...existing.member, functionName: 'head', args: [WORDS_ROW >> 64n] })
  const addsWords = !replacing && (registration === zeroHash || !!enrollment) &&
    !(wordsHead && (wordsHead.writes || wordsHead.epoch))
  if (!replacing && registration !== zeroHash && hasSafe && !unread && !addsWords) return verify()
  // Retirement, grant and possession all name this one deadline.
  let deadline = await flatDeadline(client, block)
  const root: Root = existing?.root ?? { manager: initial.manager, ...flatBootstrap(chain, owner, profile, initial.manager) }
  let seed: Uint8Array | undefined
  if (initial.holder !== 'phone' && !('joined' in initial)) seed = opened && root.manager === initial.manager
    ? hexToBytes(initial.managerSeed!) : await openManager(db, manager, initial, root)
  const ctx = context(chain, owner, root.plan, 0n, root.stamp)
  // The device's grant can predate Safe creation, or the words' own. Only sign its already
  // consumed original head again in that case, never another live edit for repair.
  const installed = !replacing && registration !== zeroHash
  const current = existing && !installed
    ? await client.readContract({ ...existing.member, functionName: 'head', args: [1n] }) : EMPTY_HEAD
  const deviceGrant = (device: Pick<Device, 'publicKey' | 'type'>) => ({
    profile: profileOf(device), material: device.publicKey, scope: safe, start: 0n, height: 0, rights: RIGHTS,
  })
  let pending = initial.pending
  // The batch is atomic, but the two signed calls can be submitted separately.
  // Resume only at the exact empty epoch committed by the journaled stamp.
  const resumeRetired = !!pending && registration === zeroHash && current.writes === 0n && current.digest === zeroHash &&
    current.epoch > 0n && pending.expected === root.grantStamp(DEVICE, current, deviceGrant(pending.device))
  const head = replacing && !resumeRetired ? { ...EMPTY_HEAD, epoch: current.epoch + 1n } : current
  const activate = async ({ device, expected }: NonNullable<Keys['pending']>) => {
    // The retirement of group 1 took every team key with it.
    const teams = initial.teams?.map(({ key: _, ...team }): Team => ({ ...team, retired: true }))
    const value = { ...browserKeys(initial), ...device, pending: undefined, tree: undefined, teams }
    const { state } = await signingState(local, value)
    if (state.registration !== expected) throw new Error('The expected replacement registration is missing.')
    assertUnlocked(db)
    if (!keyOf(db)) throw new Error('Unlock the wallet first.')
    await writeStrict(db, 'settings', [{ key: SETTING, value }])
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
        row.key.scope !== safe || row.key.profile !== profileOf({ type: typeOf(initial) }) || row.key.rights !== RIGHTS)
      throw new Error('The old device is no longer authorized.')
    if (!pending) {
      step('Encrypting the replacement device key')
      const device = await newDevice(core, typeOf(initial))
      pending = { device, registration, invalidate, head: current.digest, expected: root.grantStamp(DEVICE, head, deviceGrant(device)) }
      assertUnlocked(db)
      if (!keyOf(db)) throw new Error('Unlock the wallet first.')
      await writeStrict(db, 'settings', [{ key: SETTING, value: { ...initial, pending } }])
    }
    if (pending.expected !== root.grantStamp(DEVICE, head, deviceGrant(pending.device)))
      throw new Error('The expected replacement registration changed.')
    step('Authorizing retirement of this device and its one-time trees')
    const intent = { ctx, op: 3, body: hexToBytes(encodeAbiParameters(parseAbiParameters('uint64,uint64,uint64'), [1n, current.epoch, deadline])) }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    const onchain = await client.readContract({ ...existing.member, functionName: 'retireDigest', args: [0n, 1n, deadline] })
    if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the retirement digest.')
    retire = bytesToHex(await recordStatelessThen(
      db, core, { kind: 'flat', signer: 'member', publicKey: root.manager }, digest,
      { kind: 'flat-retire', chain, detail: safe },
      records => manager.call<Uint8Array>('flatSignRetire', { ...intent, records }),
    ))
  } else if (!resumeRetired && (head.writes !== 0n || head.epoch !== 0n || head.digest !== zeroHash)) {
    throw new Error('The device group was changed or retired. Refusing to restore it.')
  }
  let k = pending ? { ...browserKeys(initial), ...pending.device } : initial
  if (k.holder === 'phone') {
    if (installed && existing!.row.epoch !== 0n) throw new Error('The device group was changed or retired. Refusing to restore it.')
    // A refusal whose Retry-After hasn't passed refuses again before the phone is asked.
    if (relayer && local.testnet) heldRefusal('/flat/setup', true, chain)
    step(PHONE_STEP)
    const asked = await phoneGrant(env, k, root, safe, await blockTime(client, block), addsWords, installed ? existing!.row.key.material : undefined,
      value => writeStrict(db, 'settings', [{ key: SETTING, value }]))
    if (installed && hasSafe && !addsWords) return verify()
    deadline = BigInt(asked.granted.deadline)
    k = asked
  }
  step('Granting payment and message rights for this Safe')
  const next = deviceGrant(k as { publicKey: Hex; type?: Device['type'] })
  const stamp = root.grantStamp(DEVICE, head, next)
  if (installed && registration !== stamp) throw new Error('The preexisting grant does not match this wallet.')
  // A member allows leanSPHINCS:160-v1 from its creation, and no longer where its manager ended that.
  if (existing && (addsWords || next.profile === LEAN160_ID) &&
      !await client.readContract({ ...existing.member, functionName: 'active', args: [LEAN160_ID] }))
    throw new Error('This wallet doesn’t allow this key type any more.')
  /** The manager's grant of `key` at `row`, or the proof of the key itself (`possession`). */
  async function proof(possession: boolean, row = DEVICE, key: Key = next, on = head) {
    const intent = { ctx, body: editBody(row, on, key, deadline), op: possession ? 2 : 1 }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    // During replacement the grant targets the empty post-retirement head.
    if (existing && !(row === DEVICE && (installed || retire))) {
      const onchain = await client.readContract({ ...existing.member, functionName: 'editDigest', args: [0n, row, key, possession, deadline] })
      if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the grant digest.')
    }
    if (k.holder === 'phone') {
      const signed = hexToBytes((row === WORDS_ROW ? k.granted!.words! : k.granted!)[possession ? 'possession' : 'grant'])
      const holds = possession
        ? proofHolds(core, key.profile === LEAN160_ID ? 'leanSphincs160' : 'leanSphincsF', key.material, digest, signed)
        : proofHolds(core, 'leanSphincsF', root.manager, digest, signed)
      if (!await holds) throw new Error('The phone’s saved approval doesn’t hold. Nothing was submitted.')
      return signed
    }
    const { publicKey } = k
    const words = row === WORDS_ROW
    return recordStatelessThen(
      db, core, !possession ? { kind: 'flat', signer: 'member', publicKey: root.manager }
        : words ? { kind: 'flat', signer: 'member', publicKey: key.material, type: 'leanSphincs160' } : { kind: 'flat', signer: 'device', publicKey, type: k.type },
      digest, { kind: possession ? 'flat-possession' : 'flat-grant', chain, detail: safe },
      records => !possession ? manager.call<Uint8Array>('flatSignGrant', { ...intent, records })
        : words ? manager.call<Uint8Array>('flatWordsPossession', { ...intent, records }) : possess(core, k, intent, records),
    )
  }
  /** The words' own key and its two proofs. The words are open here, or the phone made it with them
   * for its approval, so the setup is where it is made: this browser keeps only its public half, as the chain shows it. */
  async function wordsGrant() {
    step('Adding the key of your recovery words')
    const material = k.holder === 'phone' ? k.granted!.words!.material
      : bytesToHex(await manager.call<Uint8Array>('openFlatWords', { seed: seed! }))
    const key: Key = { profile: LEAN160_ID, material, scope: safe, start: 0n, height: 0, rights: TEAM_RIGHTS }
    const grant = bytesToHex(await proof(false, WORDS_ROW, key, EMPTY_HEAD))
    await writeStrict(db, 'settings', [{ key: SETTING, value: { ...await stored(db), words: { manager: root.manager, payment: material } } }])
    return { key, stamp: root.grantStamp(WORDS_ROW, EMPTY_HEAD, key), grant, possession: bytesToHex(await proof(true, WORDS_ROW, key, EMPTY_HEAD)) }
  }
  // A refusal whose Retry-After hasn't passed refuses again before any key signs.
  if (relayer && local.testnet) heldRefusal('/flat/setup', true, chain)
  const grant = bytesToHex(await proof(false))
  const possession = bytesToHex(await proof(true))
  const words = addsWords ? await wordsGrant() : undefined
  let unseen = false
  if (relayer) {
    step(local.testnet ? 'Requesting the sponsored setup from the relayer' : 'Requesting sponsored setup from the local relayer')
    let overtaken = false
    const hash = await sponsorFlat(relayer, {
      chainId: chain, owner, safe, manager: k.manager, device: k.publicKey!, deadline: String(deadline), grant, possession, retire,
      resumeRetired: resumeRetired || undefined, ...(next.profile === LEAN160_ID ? { keyType: 4 as const } : {}),
      ...(words ? { words: { device: words.key.material, grant: words.grant, possession: words.possession } } : {}),
    }, () => { overtaken = true; step(ASKS_AGAIN) })
    unseen = local.testnet && !hash
    if (hash) {
      // A public RPC can trail the relayer's node by a block or two.
      const receipt = local.testnet
        ? await client.waitForTransactionReceipt({ hash, timeout: 60_000 })
        : await client.getTransactionReceipt({ hash })
      if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.to?.toLowerCase() !== MULTISEND.address.toLowerCase())
        throw new Error('Unexpected sponsored setup receipt.')
      // Overtaken, it has only the parts that were missing. The rows below say whether all are there.
      if (retire && !overtaken) {
        const events = parseEventLogs({ abi: OWNER_ABI, eventName: 'GroupRetired', logs: receipt.logs })
        if (!events.some(l => getAddress(l.address) === owner && l.args.group === 1n && l.args.epoch === head.epoch))
          throw new Error('No matching group retirement receipt.')
      }
      if (installed && !hasSafe && !overtaken) {
        const created = parseEventLogs({ abi: FACTORY_ABI, eventName: 'ProxyCreation', logs: receipt.logs })
        if (!created.some(l => getAddress(l.address) === SAFE_141.factory && l.args.proxy === safe && l.args.singleton === creation.singleton))
          throw new Error('No matching Safe creation receipt.')
      }
      const written = parseEventLogs({ abi: OWNER_ABI, eventName: 'Written', logs: receipt.logs })
      const wrote = (row: bigint, stamp: Hex) =>
        written.some(l => getAddress(l.address) === owner && l.args.row === row && l.args.stamp === stamp)
      if (!installed && !overtaken && !wrote(DEVICE, stamp)) throw new Error('No matching device registration receipt.')
      if (words && !overtaken && !wrote(WORDS_ROW, words.stamp)) throw new Error('No matching receipt for the recovery words’ key.')
    }
  } else {
    const edit = encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, DEVICE, next, { deadline, proof: grant }, possession, 0n] })
    const calls = [
      ...(retire ? [encodeFunctionData({ abi: OWNER_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline, proof: retire }, 0n] })] : []),
      ...(installed ? [] : [edit]),
      ...(words ? [encodeFunctionData({
        abi: OWNER_ABI, functionName: 'edit', args: [0n, WORDS_ROW, words.key, { deadline, proof: words.grant }, words.possession, 0n],
      })] : []),
    ]
    if (calls.length > 1) await sendFlatBatch(local, calls.map(data => ({ to: owner, value: 0n, data })))
    else await send(owner, calls[0])
  }
  // Done by another's transaction (`unseen`), it had no receipt to wait for, and the endpoint can trail.
  const missing = (what: string) => unseen ? new NotShownError(chain) : new Error(what)
  await live(local, k, undefined, async (registered, blockNumber) => {
    if (registered !== stamp) throw missing('The expected device registration is missing.')
    if (words && (await client.readContract({
      address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [WORDS_ROW], blockNumber,
    })).stamp !== words.stamp) throw missing('The registration of the recovery words’ key is missing.')
  })
  return pending ? activate(pending) : verify()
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
    env.db, env.core, { kind: 'flat', signer: 'device', publicKey: k.publicKey, type: k.type }, digest,
    { kind: message ? 'message' : 'flat-payment', chain, detail: safe },
    records => k.type === 'leanSphincs160'
      ? env.core.call<Uint8Array>('flatL160Vote', { ...deviceKey160(k), ...intent, records })
      : env.core.call<Uint8Array>('flatSignVote', { ...deviceKey(k), ...intent, records }),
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

/** A team Safe at one block, and this browser's live payment key for it with its row's context. */
async function readTeam(local: Local, k: Saved, safe: Address) {
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  if (k.pending) throw new Error('Open the local wallet again to finish device replacement.')
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe: own } = await addresses(local, k.manager)
  if (safe === own) throw new Error('This is the wallet’s own Safe.')
  const blockNumber = await local.client.getBlockNumber()
  const [{ member, plan, root }, read] = await Promise.all([
    readMember(local, owner, k.manager, blockNumber), readTeamSafe(local, safe, owner, blockNumber),
  ])
  const state: TeamAccount = { owner, safe, ...read }
  const team = k.teams?.find(t => t.chain === local.chain && t.safe === safe && !t.retired)
  if (!team) return { blockNumber, member, root, state }
  const [row, allowed] = await Promise.all([
    local.client.readContract({ ...member, functionName: 'rowAt', args: [BigInt(team.row)] }),
    local.client.readContract({ ...member, functionName: 'active', args: [team.key ? profileOf(team.key) : profile] }),
  ])
  const { key } = row
  if (!allowed || row.stamp !== team.registration || !team.key || key.profile !== profileOf(team.key) || key.material !== team.key.publicKey ||
      key.scope !== safe || key.rights !== TEAM_RIGHTS || key.height !== 0) return { blockNumber, member, root, state, team, row }
  state.registration = team.registration
  state.row = BigInt(team.row)
  return { blockNumber, member, root, state, team, row, ctx: context(local.chain, owner, plan, BigInt(team.row), row.stamp) }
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
    const { state, member, root, team, row: live, blockNumber } = await readTeam(local, k, getAddress(safe))
    if (state.registration) return state
    if (team && (!team.key || live?.stamp !== zeroHash)) throw new Error('The row of this Safe’s payment key changed.')
    const teams = k.teams ?? []
    const row = team ? BigInt(team.row) : TEAM_ROW + BigInt(teams.length)
    if (!team && (await client.readContract({ ...member, functionName: 'rowAt', args: [row] })).stamp !== zeroHash)
      throw new Error('The next payment key row is in use.')
    await openManager(db, manager, k, root)
    step('Creating and encrypting a payment key for this Safe')
    // Of the type of the wallet's own payment key, which its setup allowed in the member.
    const key = team?.key ?? await newDevice(core, k.type)
    const { owner } = state
    const head = await client.readContract({ ...member, functionName: 'head', args: [1n] })
    const next = { profile: profileOf(key), material: key.publicKey, scope: state.safe, start: 0n, height: 0, rights: TEAM_RIGHTS }
    const entry: Team = { chain, safe: state.safe, row: String(row), registration: root.grantStamp(row, head, next), key }
    k = { ...k, teams: team ? teams.map(t => t === team ? entry : t) : [...teams, entry] }
    assertUnlocked(db)
    await writeStrict(db, 'settings', [{ key: SETTING, value: k }])
    const deadline = await flatDeadline(client, blockNumber)
    const ctx = context(chain, owner, root.plan, 0n, root.stamp)
    const body = editBody(row, head, next, deadline)
    const proof = async (possession: boolean) => {
      const intent = { ctx, body, op: possession ? 2 : 1 }
      const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
      const onchain = await client.readContract({ ...member, functionName: 'editDigest', args: [0n, row, next, possession, deadline] })
      if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the grant digest.')
      return bytesToHex(await recordStatelessThen(
        db, core, possession ? { kind: 'flat', signer: 'device', publicKey: key.publicKey, type: key.type } : { kind: 'flat', signer: 'member', publicKey: root.manager },
        digest, { kind: possession ? 'flat-possession' : 'flat-grant', chain, detail: state.safe },
        records => possession ? possess(core, key, intent, records) : manager.call<Uint8Array>('flatSignGrant', { ...intent, records }),
      ))
    }
    // A refusal whose Retry-After hasn't passed refuses again before any key signs.
    if (relayer && local.testnet) heldRefusal('/flat/grant', true, chain)
    step('Granting payment rights for this Safe')
    const grant = await proof(false)
    const possession = await proof(true)
    let unseen = false
    if (relayer) {
      step(local.testnet ? 'Requesting the sponsored grant from the relayer' : 'Requesting the sponsored grant from the local relayer')
      const hash = await grantFlat(relayer, {
        chainId: chain, owner, safe: state.safe, manager: k.manager, row: entry.row, device: key.publicKey,
        deadline: String(deadline), grant, possession, ...(key.type === 'leanSphincs160' ? { keyType: 4 as const } : {}),
      }, undefined, () => step(ASKS_AGAIN))
      unseen = local.testnet && !hash
      if (hash) {
        // A public RPC can trail the relayer's node by a block or two.
        const receipt = local.testnet
          ? await client.waitForTransactionReceipt({ hash, timeout: 60_000 })
          : await client.getTransactionReceipt({ hash })
        if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.to?.toLowerCase() !== MULTISEND.address.toLowerCase())
          throw new Error('Unexpected sponsored grant receipt.')
        const events = parseEventLogs({ abi: OWNER_ABI, eventName: 'Written', logs: receipt.logs })
        if (!events.some(l => getAddress(l.address) === owner && l.args.row === row && l.args.stamp === entry.registration))
          throw new Error('No matching payment key registration receipt.')
      }
    } else await local.send(owner, encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit', args: [0n, row, next, { deadline, proof: grant }, possession, 0n],
    }))
    return whenShown(local, async () => {
      const granted = (await readTeam(local, await stored(db), state.safe)).state
      if (granted.registration !== entry.registration) throw unseen ? new NotShownError(chain) : new Error('The expected payment key registration is missing.')
      return granted
    })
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
    await writeStrict(env.db, 'settings', [{ key, value }])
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
  await navigator.locks.request(NOTICES, async () => writeStrict(db, 'settings', [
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
async function savedPayments(db: IDBDatabase, local: Local) {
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
    // signed for a relayer that this build doesn't name: it can't be handed in again from here
    ...(saved.url !== undefined && saved.url !== flatRelayUrl() ? { elsewhere: true as const } : {}),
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
  await writeStrict(db, 'settings', [{ key: saved.slot ?? PAYMENT, value }])
  return value
}

const notFound = (e: unknown) =>
  ['TransactionNotFoundError', 'TransactionReceiptNotFoundError', 'BlockNotFoundError'].includes((e as Error)?.name)

/** The transaction the approval's hint names, checked again as at first. Undefined once it left
 * the chain: its block is gone or another. An RPC that still has the block but not the
 * transaction is behind or inconsistent: the hint stays, and the check fails. */
async function recheckIncluded(local: Local, saved: PendingPayment & { included: Included }) {
  const { included } = saved
  const run = await executionOf(local, saved.safe, included.winner, included.transaction)
    .catch(e => { if (notFound(e)) return undefined; throw e })
  if (run) return run
  const block = await local.client.getBlock({ blockNumber: BigInt(included.block) })
    .catch(e => { if (notFound(e)) return undefined; throw e })
  if (block?.hash === included.blockHash)
    throw new Error(`The RPC did not return the transaction in block ${included.block}. The approval is still pending. Check again.`)
  return undefined
}

/** The person names the chain transaction that ran a waiting payment: their own account sent it,
 * so nobody told the wallet its hash, and a search of the chain's logs may not reach it. The
 * transaction is read from the chain, which needs no history: the Safe's own event in it has to
 * name this payment, or the payment that this one cancels (flat-receipt.ts, executionOf). It is
 * kept with the approval as the transaction seen, and the usual check goes on from it. */
export function noteOwnTransaction(env: Env, local: Local, expected: Hex, transaction: Hex) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => overSaved(env.db, async () => {
    const saved = await pendingPayment(env.db, local, expected)
    if (!saved) throw new Error('Review the pending transaction again.')
    if (!isHash(transaction)) throw new Error(NOT_A_HASH)
    if (await local.client.getChainId() !== saved.chain) throw new Error('The chain changed.')
    for (const hash of saved.original ? [saved.hash, saved.original.hash] : [saved.hash]) {
      const run = await executionOf(local, saved.safe, hash, transaction).catch(e => { if (notFound(e)) return undefined; throw e })
      if (run) return void await noteIncluded(env.db, saved, run)
    }
    throw new Error(NOT_THIS_PAYMENT)
  }))
}
export const NOT_A_HASH = 'That isn’t a transaction hash: it has 0x and 64 more characters.'
export const NOT_THIS_PAYMENT = 'This transaction didn’t run this payment on this network. Check the hash.'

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

/** Whether a saved payment's route is still this build's: the relayer it was signed for. One signed
 * without a fee is no relayer's. Whoever has a payment's bytes can send it, whichever relayer it
 * names (ownSendCall), and a cancellation for the own account asks none (signOwnCancel). */
const sameRoute = (saved: Held, local: Local) => saved.url === undefined || saved.url === local.relayer

/** A payment for the person's own account to send, their own choice at its review: it names no fee
 * and no relayer, and nothing here sends it. Signed and saved like any payment, it waits as the
 * pending one until its nonce is used; ownSendCall hands out its bytes. Returns its Safe
 * transaction hash. */
export async function signOwnPayment(env: Env, local: Local, intent: FlatIntent | SafeTx, step = stepNone, tree?: FlatTree, reviewed?: Hex | FlatAccount) {
  await refuseWhilePhoneAsks()
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const { state, approval, signed } = await approvePayment(env, local, intent, step, undefined, tree, { reviewed, own: true })
    await saveApproval(env, local, state, approval, signed, step)
    return approval.hash
  })
}

/** What the person's own account sends to run a saved payment: a call to the Safe with no value.
 * `fee`: what the Safe pays the receiver its payment names, whoever sends it (a payment signed
 * for a relayer); none where it was signed without one. */
export interface OwnCall {
  chain: number
  to: Address
  data: Hex
  /** the payment's Safe transaction hash */
  hash: Hex
  fee?: { total: bigint; receiver: Address }
}

/** The call that runs the saved payment `expected`, for the person's own account to send in place
 * of a relayer: their own choice, each time. Checked first as a resend is (checkSaved): its nonce is
 * open, the key that signed is registered as it was, the Safe can pay, and the call simulates.
 * Nothing is sent from here and no key signs. From here on the signed bytes are out of this
 * browser: whoever has them can send them until the nonce is used. */
export async function ownSendCall(env: Env, local: Local, expected: Hex, step = stepNone): Promise<OwnCall> {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => overSaved(env.db, async () => {
    const saved = await pendingPayment(env.db, local, expected)
    if (!saved) throw new Error('No matching pending payment.')
    // Whichever relayer this build names: the bytes go to the person, and a fee they name is paid
    // to the account they were signed for.
    if (await local.client.getChainId() !== saved.chain) throw new Error('The chain changed.')
    step('Checking the saved payment')
    if ((await checkSaved(env, local, saved, step, true)).included) throw new Error('This transaction is on the chain already. Check its receipt.')
    const tx = fromService(saved.safeTx)
    const total = mostPaid(tx)
    return { chain: saved.chain, to: saved.safe, data: approvedInput(saved), hash: saved.hash, ...(total ? { fee: { total, receiver: tx.refundReceiver } } : {}) }
  }))
}

/** Keep signed bytes local until the user chooses to send them. Even a
 * simulation would disclose the usable signature to the RPC. */
export async function holdFlatPayment(env: Env, local: Local, intent: FlatIntent | SafeTx, step = stepNone, quote: FlatQuote | undefined, tree: FlatTree) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    if (!tree) throw new Error('Only D6 payments can be held.')
    const { k, approval } = await approvePayment(env, local, intent, step, quote, tree, { hold: true })
    await writeStrict(env.db, 'settings', [{ key: SETTING, value: { ...k, tree: { ...k.tree, held: approval } } }])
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
  const { plan } = flatBootstrap(local.chain, owner, profile, k.manager)
  const row = DEVICE + 1n
  const id = manifest.profiles.d6.id as Hex
  if (!tree || tree.device !== registration || reviewed.device !== registration || tree.material !== reviewed.material ||
      tree.start !== reviewed.start || tree.stamp !== reviewed.stamp || tree.stamp === zeroHash ||
      (issuer && issuer !== bytesToHex(context(local.chain, owner, plan, 0n, k.tree!.issuer))))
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
  return context(local.chain, owner, plan, row, live.stamp)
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
  options: { original?: PendingPayment; reviewed?: Hex | FlatAccount; request?: FlatRequest; hold?: true; site?: string; own?: true } = {}) {
  const { original, reviewed, request, hold, site, own } = options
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
      BigInt(original.safeTx.nonce) !== nonce || intentOf(original).kind === 'cancel' || (!own && !sameRoute(original, local))))
    throw new Error('Review the current signed payment before cancelling.')
  if (cancel && (hold || (!tree && !original))) throw new Error('Only a pending payment or a D6 payment nonce can be cancelled.')
  if (!tree && state.tree && nonce < BigInt(state.tree.start + 2))
    throw new Error('Review the D6 payment before signing.')
  if (request && intent.kind !== 'eth') throw new Error('Imported requests are ETH payments.')
  // Without a quote where a relayer is configured, the payment names no fee and no relayer sends
  // it: only as the person's own choice (`own`), never because a quote is missing.
  if ((own ? !!quote : local.relayer !== quote?.url || flatRelayUrl() !== quote?.url) ||
      (quote && (quote.chain !== chain || quote.safe !== safe || quote.registration !== registration)))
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

/** The cancellation of the pending payment `expected`, for the person's own account to send
 * (signOwnPayment): it names no fee. It takes the payment's record, keeping it inside, as any
 * cancellation does. Returns its Safe transaction hash. */
export async function signOwnCancel(env: Env, local: Local, expected: Hex, step = stepNone, tree?: FlatTree) {
  await refuseWhilePhoneAsks()
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, async () => {
    const saved = await pendingPayment(env.db, local, expected)
    if (!saved) throw new Error('Review the current signed payment before cancelling.')
    const intent: FlatIntent = { kind: 'cancel', nonce: BigInt(saved.safeTx.nonce) }
    const { state, approval, signed } = await approvePayment(env, local, intent, step, undefined, tree, { original: saved, own: true })
    await saveApproval(env, local, state, approval, signed, step, saved)
    return approval.hash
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

/** Saves a signed approval as the pending payment, sealed, before anything else is done with it. */
async function saveApproval(env: Env, local: Local, state: FlatAccount, approval: Held, at: { block: bigint; head: GroupHead },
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
  await writeStrict(env.db, 'settings', [{ key: slot ?? PAYMENT, value }], original ? 'put' : 'add')
  step(PAYMENT_SAVED)
}

async function sendApproval(env: Env, local: Local, state: FlatAccount, approval: Held, at: { block: bigint; head: GroupHead },
  step: typeof stepNone, original?: PendingPayment) {
  await saveApproval(env, local, state, approval, at, step, original)
  return overSaved(env.db, () => finishPayment(env, local, step, false, approval.hash))
}

/** With a gas price, as a Safe refunds nothing in a call without one, and at most what was signed in
 * any other. Twice today's: the call can run on a later block, and a node refuses it if the price is
 * below that block's (on Arbitrum it moves with every block). */
export async function simulatePayment(local: Local, safe: Address, data: Hex) {
  const { client, account, relayer } = local
  const result = await client.call({ to: safe, data, account, gasPrice: relayer ? 2n * await client.getGasPrice() : undefined })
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
        const stamp = paysOwnSafe(id) ? approval.registration : id === DEVICE + 1n ? approval.treeStamp : undefined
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
      run = await usedNonce(local, safe, intended, saved.original ? [saved.hash, saved.original.hash] : [saved.hash], start, blockNumber)
    }
    const winner = run
    const match = winner.safeHash === saved.hash ? saved : saved.original?.hash === winner.safeHash ? saved.original : undefined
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

/** What stands before a saved payment's bytes go out, to a relayer or to the person's own account.
 * Where its nonce is used, the transaction that ran it, or a refusal where another outcome did.
 * Else, with `missing` (nobody is known to have the bytes): the nonce is open, the key that signed
 * is registered as it was, the Safe can pay, and the call simulates. `saved` comes back without its
 * hint where the transaction seen earlier left the chain. */
async function checkSaved(env: Env, local: Local, pending: PendingPayment, step: typeof stepNone, missing: boolean):
  Promise<{ saved: PendingPayment; included?: { hash: Hex; payment: bigint } }> {
  let saved = pending
  const { safe, hash } = saved
  const tx = fromService(saved.safeTx)
  const intent = intentOf(saved)
  const data = approvedInput(saved)
  const k = await stored(env.db)
  const { state, blockNumber } = await signingState(local, k, saved.cosigner)
  if (state.safe !== safe) throw new Error('The pending payment belongs to another Safe.')
  if (state.nonce > tx.nonce) {
    // A transaction seen earlier needs no history; otherwise search for it.
    const winner = (saved.included && await recheckIncluded(local, saved as PendingPayment & { included: Included })) ||
      await usedNonce(local, safe, tx.nonce, saved.original ? [hash, saved.original.hash] : [hash], BigInt(saved.block), blockNumber)
    if (winner.safeHash !== hash || !winner.success)
      throw new Error('Another outcome used this nonce. Check the chain without retrying.')
    return { saved, included: { hash: winner.receipt.transactionHash, payment: winner.refund } }
  }
  if (!missing) return { saved }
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
  return { saved }
}

/** A payment signed without a fee where a relayer is configured: no relayer sends it. */
export const OWN_SEND_WAITS = 'This transaction waits for you to send it from your own account.'

async function finishPayment(env: Env, local: Local, step: typeof stepNone, resume: boolean, expected?: Hex) {
  const found = await pendingPayment(env.db, local, expected)
  if (!found) throw new Error('No matching pending payment.')
  let saved = found
  const { safe, hash, signatures, url } = saved
  const { client } = local
  // signed for the person's own account to send (signOwnPayment): nothing here sends it
  const own = !url && !!local.relayer
  if ((!own && (url !== local.relayer || url !== flatRelayUrl())) || await client.getChainId() !== saved.chain) throw new Error('The relayer or chain changed.')
  const tx = fromService(saved.safeTx)
  const intent = intentOf(saved)
  const data = approvedInput(saved)
  const recover = async (missing: boolean) => {
    const checked = await checkSaved(env, local, saved, step, missing)
    saved = checked.saved
    return checked.included
  }

  if (resume) step('Checking the saved payment')
  let included = !resume || !url ? await recover(true) : undefined
  if (!included && own) throw new Error(OWN_SEND_WAITS)
  if (!included) {
    step(url ? `Checking delivery through the ${local.testnet ? '' : 'local '}relayer` : 'Sending the simulated transaction')
    included = url
      ? await deliverFlat({ ...saved, url }, tx, signatures, resume ? recover : undefined)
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
  // The Safe's own event for this payment, in a transaction that went through: whoever sent it, and
  // however it reached the Safe.
  if (receipt.status !== 'success' || receipt.transactionHash !== included.hash) throw new Error('The transaction does not match the signed payment.')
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
