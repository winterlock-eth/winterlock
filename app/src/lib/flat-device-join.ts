// One more browser that pays from a wallet, with a key of its own and without the wallet's words.
// Two short exchanges, both by copying a text from one browser to the other:
//
//   1. the wallet shows a code (inviteDevice): its network and manager key, the empty block of rows
//      the new key goes in, the key's type, the device group's head and a deadline;
//   2. the new browser checks all of that on chain, makes its key and answers (joinWallet) with
//      what the signer app answers to the same request (docs/signer-protocol.md, kind 09): the key
//      and the proof that it holds it;
//   3. the person compares the key's eight words on both, and the wallet's manager key, in this
//      browser or on the phone, grants it (addDevice).
//
// Nothing here is secret. A changed code or answer fails a check or shows other words, and a code
// for another wallet shows another address.
import { type Address, type Hex, bytesToHex, concatHex, encodeFunctionData, hexToBytes, keccak256, size, slice, stringToHex, toHex, zeroHash } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import type { Key } from './flat-bootstrap'
import { remove, setting, writeStrict } from './db'
import { FLAT_DEADLINE_WINDOW, blockTime } from './flat-deadline'
import { freeBlock, readDevices } from './flat-devices'
import { LEAN160_ID } from './flat-lean160'
import {
  DEVICE_BLOCKS, type Env, FLAT_VAULT_LOCK, type JoinedKeys, type Local, NO_WORDS, NotShownError, OWNER_ABI, WALLET_VERSION, addresses, blockRow, context, editBody, newDevice,
  possess, openManager, readMember, readPendingFlat, readSafe, requireNoPayment, resolveFlatPayment, savedKeys, stored, whenShown,
} from './flat-owner'
import { PHONE_STEP } from './flat-phone'
import { ASKS_AGAIN, flatRelayUrl, grantFlat, heldRefusal } from './flat-relay'
import { assertWalletProfile } from './browser-profile'
import { type Core, Refused, recordStatelessThen } from './keylog'
import { OwnNotSent } from './own-manage'
import { assertUnlocked, keyOf } from './sealed'
import { askPhone } from './signer-exchange'
import { type PaymentType, type SignerRequest, checkReply, signerRequest } from './signer-request'

const F = manifest.profiles.leanSphincsF.id as Hex
/** The rights of a key for the wallet's own Safe: payments and messages. */
const RIGHTS = 24
const TYPES: PaymentType[] = ['leanSphincsF', 'leanSphincs160']
/** The wallet's last code, kept while it can still be answered. */
const INVITE = 'flat-invite.v1'
/** What a code must have left to be shown again, and to be answered: the relayer wants 5 minutes. */
const SHOW_LEFT = 1_200n
const ANSWER_LEFT = 600n
/** The manager's approvals this open wallet has, by the digest they sign: tried again after a
 * refusal, the same one is sent, so the phone isn't asked twice and the key doesn't sign twice. */
const approvals = new WeakMap<IDBDatabase, { digest: Hex; grant: Hex }>()

export const JOIN_REFUSED = {
  code: 'This isn’t a code from a wallet. Copy the whole code from your wallet’s “Add a device”.',
  answer: 'This isn’t the new device’s answer. Copy the whole answer it shows.',
  changed: 'This isn’t the device whose eight words you compared. Start again with a new code.',
  other: 'This answer is for another code. Paste this code on the new device, then copy its answer.',
  stale: 'This code is out of date. Make a new one in your wallet, under “Add a device”.',
  moved: 'Your devices changed since this code was made. Start again with a new code.',
  full: 'Sixteen devices are in your wallet’s list, as many as it can have. Remove one first.',
  taken: 'This browser has a wallet already.',
  unlisted: (chain: number) => `This code is for a network this wallet doesn’t work on (${chain}).`,
}

export interface Invite {
  chain: number
  /** the wallet's first manager key, which its addresses come from */
  manager: Hex
  block: number
  type: PaymentType
  head: { digest: Hex; epoch: bigint; writes: bigint }
  deadline: bigint
}

// --- the two texts: a word that says what it is, then bytes as base64url, the last four a check
// that all of it was copied ---

const text = (word: string, body: Hex) =>
  word + btoa(String.fromCharCode(...hexToBytes(concatHex([body, slice(keccak256(body), 0, 4)])))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '')

/** The bytes of a pasted text, spaces and line breaks around and in it ignored; undefined for any
 * other text. */
function untext(word: string, pasted: string): Hex | undefined {
  const t = pasted.replace(/\s+/g, '')
  if (!t.startsWith(word) || !/^[A-Za-z0-9_-]+$/.test(t.slice(word.length))) return
  try {
    const all = bytesToHex(Uint8Array.from(atob(t.slice(word.length).replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0)))
    const body = slice(all, 0, size(all) - 4)
    return slice(keccak256(body), 0, 4) === slice(all, size(all) - 4) ? body : undefined
  } catch {
    return
  }
}

const CODE = 'winterlock-join-1.'
const ANSWER = 'winterlock-key-1.'
const FIELDS = [8, 32, 1, 1, 32, 8, 8, 8]
const LENGTH = FIELDS.reduce((a, b) => a + b, 0)

export function inviteText({ chain, manager, block, type, head, deadline }: Invite): string {
  const values = [chain, manager, block, TYPES.indexOf(type), head.digest, head.epoch, head.writes, deadline]
  return text(CODE, concatHex(values.map((v, i) => typeof v === 'string' ? v : toHex(v, { size: FIELDS[i] }))))
}

export function readInvite(pasted: string): Invite {
  const body = untext(CODE, pasted)
  if (!body || size(body) !== LENGTH) throw new Refused(JOIN_REFUSED.code)
  let at = 0
  const [chain, manager, block, type, digest, epoch, writes, deadline] = FIELDS.map(n => slice(body, at, (at += n)))
  const invite = {
    chain: Number(BigInt(chain)), manager, block: Number(block), type: TYPES[Number(type)],
    head: { digest, epoch: BigInt(epoch), writes: BigInt(writes) }, deadline: BigInt(deadline),
  }
  if (!Number.isSafeInteger(invite.chain) || !invite.type || invite.block >= DEVICE_BLOCKS) throw new Refused(JOIN_REFUSED.code)
  return invite
}

// --- what both sides derive from a code ---

/** The wallet of a code: its addresses, checked contracts included, and what its manager signs in. */
async function walletOf(local: Local, { chain, manager }: Pick<Invite, 'chain' | 'manager'>) {
  const { owner, safe } = await addresses(local, manager)
  const { root } = await whenShown(local, async () => readMember(local, owner, manager, await local.client.getBlockNumber()))
  return { owner, safe, root, ctx: context(chain, owner, root.plan, 0n, root.stamp) }
}
type Wallet = Awaited<ReturnType<typeof walletOf>>

const keyFor = (type: PaymentType, material: Hex, safe: Address): Key =>
  ({ profile: type === 'leanSphincs160' ? LEAN160_ID : F, material, scope: safe, start: 0n, height: 0, rights: RIGHTS })

const common = ({ chain, manager, type, block, head, deadline }: Invite, { root, safe }: Wallet) => ({
  chain, genesis: manager, plan: root.plan, stamp: root.stamp, signer: { profile: 'leanSphincsF', material: root.manager },
  profile: type, row: blockRow(block), head, scope: safe, rights: RIGHTS, deadline,
} as const)
/** The request the code stands for, whose reply the answer is. */
const enrolment = (invite: Invite, wallet: Wallet) => signerRequest({ kind: 'enrol', ...common(invite, wallet) })

/** The eight words of a key, as every screen shows them for it. */
export const checkCode = (core: Core, material: Hex) => core.call<string>('flatL160CheckCode', { material: hexToBytes(material) })

/** The chain at one block, where it stands for this code: its head, its block's rows and the time. */
async function standing(local: Local, invite: Pick<Invite, 'manager' | 'block'>, { owner }: Wallet) {
  return whenShown(local, async () => {
    const block = await local.client.getBlockNumber()
    const row = blockRow(invite.block)
    const [{ member }, devices, time] = await Promise.all([
      readMember(local, owner, invite.manager, block), readDevices(local, owner, block), blockTime(local.client, block),
    ])
    const [head, there] = await Promise.all([
      local.client.readContract({ ...member, functionName: 'head', args: [1n] }), local.client.readContract({ ...member, functionName: 'rowAt', args: [row] }),
    ])
    return { block, member, devices, time, head, there }
  })
}
const sameHead = (a: Invite['head'], b: Invite['head']) => a.digest === b.digest && a.epoch === b.epoch && a.writes === b.writes

// --- the wallet that has the words, or whose phone has them ---

/** This wallet's record, where it can add a device. */
async function managing(env: Env, local: Local) {
  const k = await stored(env.db)
  if ('joined' in k) throw new Refused(NO_WORDS)
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  if (k.pending) throw new Error('Open the local wallet again to finish device replacement.')
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  return k
}

/** The code for one more device, for the first empty block of rows: the last one shown while it
 * can still be answered, so that closing the panel in between changes nothing. The new key is a
 * leanSPHINCS:160-v1 one, which a member allows unless its manager ended that. */
export async function inviteDevice(env: Env, local: Local): Promise<string> {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const { manager } = await managing(env, local)
    const { owner } = await addresses(local, manager)
    const lean = await local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    const type = lean ? 'leanSphincs160' : 'leanSphincsF'
    const now = await standing(local, { manager, block: 0 }, await walletOf(local, { chain: local.chain, manager }))
    const block = freeBlock(now.devices)
    if (block === undefined) throw new Refused(JOIN_REFUSED.full)
    const kept = await setting<string>(env.db, INVITE)
    if (kept) {
      const i = readInvite(kept)
      if (i.chain === local.chain && i.manager === manager && i.type === type && i.block === block && sameHead(i.head, now.head) && i.deadline >= now.time + SHOW_LEFT)
        return kept
    }
    const code = inviteText({ chain: local.chain, manager, block, type, head: now.head, deadline: now.time + FLAT_DEADLINE_WINDOW })
    await writeStrict(env.db, 'settings', [{ key: INVITE, value: code }])
    return code
  })
}

/** Refused where the answer isn't one, or is for another code. */
async function openAnswer(core: Core, request: SignerRequest, answer: string) {
  const bytes = untext(ANSWER, answer)
  if (!bytes || size(bytes) < 37 || slice(bytes, 0, 5) !== concatHex([stringToHex('WLA1'), toHex(request.kind, { size: 1 })])) throw new Refused(JOIN_REFUSED.answer)
  if (slice(bytes, 5, 37) !== request.hash) throw new Refused(JOIN_REFUSED.other)
  const { material, proofs: [possession] } = await checkReply(core, request, hexToBytes(bytes)).catch(() => { throw new Refused(JOIN_REFUSED.answer) })
  return { material: material!, possession: possession.proof }
}

/** `answer`: the text all of this was read from; `code`: the key's eight words. */
export interface NewDevice { chain: number; safe: Address; type: PaymentType; material: Hex; code: string; answer: string }

/** The device that gave `answer` to the wallet's `code`, its proof checked: for the review. */
export async function readAnswer(env: Env, local: Local, code: string, answer: string): Promise<NewDevice> {
  const invite = readInvite(code)
  const { manager } = await managing(env, local)
  if (invite.chain !== local.chain || invite.manager !== manager) throw new Refused(JOIN_REFUSED.other)
  const wallet = await walletOf(local, invite)
  const { material } = await openAnswer(env.core, enrolment(invite, wallet), answer)
  return { chain: local.chain, safe: wallet.safe, type: invite.type, material, code: await checkCode(env.core, material), answer }
}

/** Grants the key of the device `reviewed` (readAnswer), whose words the person compared, and no
 * other: the manager's key signs here, or on the phone, and the relayer sends
 * it. The chain has to stand as the code says, and is read again after. Granted already, it signs
 * nothing. */
export function addDevice(env: Env, manager: Core, local: Local, code: string, reviewed: Pick<NewDevice, 'answer' | 'material'>, step: (label: string) => void = () => {}) {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const { db, core } = env
    const { client, chain, relayer, testnet } = local
    if (!local.own && relayer !== flatRelayUrl()) throw new Error('The configured relayer changed.')
    const k = await managing(env, local)
    const invite = readInvite(code)
    if (invite.chain !== chain || invite.manager !== k.manager) throw new Refused(JOIN_REFUSED.other)
    const wallet = await walletOf(local, invite)
    const { owner, safe, root, ctx } = wallet
    const { material, possession } = await openAnswer(core, enrolment(invite, wallet), reviewed.answer)
    if (material !== reviewed.material) throw new Refused(JOIN_REFUSED.changed)
    const { type, head, deadline } = invite
    const row = blockRow(invite.block)
    const key = keyFor(type, material, safe)
    const stamp = root.grantStamp(row, head, key)
    const now = await standing(local, invite, wallet)
    if (now.there.stamp !== stamp) {
      if (now.devices.some(d => d.block === invite.block) || !sameHead(now.head, head)) throw new Refused(JOIN_REFUSED.moved)
      // a look at the chain for the own account asks for no time to spare: what was handed out can land until its deadline
      if (deadline < now.time + (local.own === 'check' ? 0n : ANSWER_LEFT)) throw new Refused(JOIN_REFUSED.stale)
      const intent = { ctx, op: 1, body: editBody(row, head, key, deadline) }
      const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
      if (await client.readContract({ ...now.member, functionName: 'editDigest', args: [0n, row, key, false, deadline] }) !== bytesToHex(digest))
        throw new Error('The flat owner disagrees with the grant digest.')
      // A refusal whose Retry-After hasn't passed refuses again before any key signs.
      if (relayer && testnet) heldRefusal('/flat/device', true, chain)
      let grant: Hex
      const approved = approvals.get(db)
      if (approved?.digest === bytesToHex(digest)) grant = approved.grant
      // for the own account, a look at the chain signs nothing
      else if (local.own === 'check') throw new OwnNotSent()
      else if (k.holder === 'phone') {
        step(PHONE_STEP)
        // the phone shows the key's words, and its reply's proof is checked against this request
        const reply = await askPhone(env, signerRequest({ kind: 'grant', holder: 'device', material, retire: false, ...common(invite, wallet) }))
        grant = reply.proofs[0].proof
      } else {
        step('Signing with your manager key')
        await openManager(db, manager, k, root)
        grant = bytesToHex(await recordStatelessThen(
          db, core, { kind: 'flat', signer: 'member', publicKey: root.manager }, digest, { kind: 'flat-grant', chain, detail: safe },
          records => manager.call<Uint8Array>('flatSignGrant', { ...intent, records }),
        ))
      }
      assertUnlocked(db)
      approvals.set(db, { digest: bytesToHex(digest), grant })
      step('Adding the device')
      if (relayer) {
        const hash = await grantFlat(relayer, {
          chainId: chain, owner, safe, manager: k.manager, row: String(row), device: material, deadline: String(deadline), grant, possession,
          ...(type === 'leanSphincs160' ? { keyType: 4 as const } : {}),
        }, 'device', () => step(ASKS_AGAIN))
        // A public RPC can trail the relayer's node by a block or two.
        if (hash) {
          const receipt = testnet ? await client.waitForTransactionReceipt({ hash, timeout: 60_000 }) : await client.getTransactionReceipt({ hash })
          if (receipt.status !== 'success' || receipt.transactionHash !== hash) throw new Error('Unexpected grant receipt.')
        }
      } else await local.send(owner, encodeFunctionData({
        abi: OWNER_ABI, functionName: 'edit', args: [0n, row, key, { deadline, proof: grant }, possession, 0n],
      }))
      await whenShown(local, async () => {
        const live = await client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })
        if (live.stamp !== stamp) throw testnet ? new NotShownError(chain) : new Error('The device isn’t registered on chain.')
      })
    }
    await remove(db, 'settings', INVITE)
  })
}

// --- the browser that joins ---

export interface Joining { chain: number; safe: Address; answer: string; code: string }

const joiningOf = async (core: Core, local: Local, k: JoinedKeys): Promise<Joining> =>
  ({ chain: k.chain, safe: (await addresses(local, k.manager)).safe, answer: k.asked!.answer, code: await checkCode(core, k.publicKey) })

/** The answer this browser gave and waits with, if it does. */
export async function currentJoin(env: Env, local: Local): Promise<Joining | undefined> {
  const k = await savedKeys(env.db)
  return k && 'joined' in k && k.enrolling && k.asked ? joiningOf(env.core, local, k) : undefined
}

/** Answers a wallet's code: everything it says is read from the chain first, then this browser makes
 * its key, seals it and proves that it holds it. Asked with a new code of the same wallet, the same
 * key answers. In a browser whose own key was removed from a wallet, a new key does, once no
 * payment that the old one signed can still go out. */
export async function joinWallet(env: Env, local: Local, code: string, step: (label: string) => void = () => {}): Promise<Joining> {
  const invite = readInvite(code)
  if (invite.chain !== local.chain) throw new Error('The wallet’s network changed. Paste the code again.')
  const { db, core } = env
  const removed = async (k: JoinedKeys) => {
    const row = blockRow(k.block)
    const { owner } = await addresses(local, k.manager)
    const { stamp, key } = await local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })
    return stamp === zeroHash || key.material !== k.publicKey
  }
  const before = await savedKeys(db)
  if (before && 'joined' in before && !before.enrolling && before.chain === local.chain && await removed(before)) {
    // what the removed key signed can end only now: nothing else would record it
    for (let p; (p = await readPendingFlat(env, local));) await resolveFlatPayment(env, local, p.hash, step)
  }
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    await assertWalletProfile(db)
    assertUnlocked(db)
    if (!keyOf(db)) throw new Error('Unlock the wallet first.')
    await requireNoPayment(db)
    const saved = await savedKeys(db)
    if (saved && (!('joined' in saved) || (!saved.enrolling && (saved.chain !== local.chain || !await removed(saved))))) throw new Refused(JOIN_REFUSED.taken)
    step('Checking the wallet')
    const wallet = await walletOf(local, invite)
    const { owner, safe, root, ctx } = wallet
    const now = await standing(local, invite, wallet)
    await readSafe(local, safe, owner, now.block)
    if (now.devices.some(d => d.block === invite.block) || !sameHead(now.head, invite.head) || invite.deadline < now.time + ANSWER_LEFT)
      throw new Refused(JOIN_REFUSED.stale)
    const request = enrolment(invite, wallet)
    const recorded = invite.type === 'leanSphincs160' ? invite.type : undefined
    const mine = saved && 'joined' in saved && saved.enrolling && saved.chain === invite.chain && saved.manager === invite.manager && saved.type === recorded
    if (!mine) step('Creating and encrypting this browser’s payment key')
    const { type, publicKey, key160, seed, keptLeaves, deviceDerivation } = mine ? saved : await newDevice(core, recorded)
    const device = { ...(type ? { type, key160 } : {}), deviceDerivation, publicKey, seed, keptLeaves }
    const base: JoinedKeys = { version: WALLET_VERSION, joined: true, enrolling: true, block: invite.block, manager: invite.manager, chain: invite.chain, ...device }
    // the key is kept before it signs anything
    await writeStrict(db, 'settings', [{ key: FLAT_VAULT_LOCK, value: base }])
    const row = blockRow(invite.block)
    const key = keyFor(invite.type, publicKey, safe)
    const intent = { ctx, op: 2, body: editBody(row, invite.head, key, invite.deadline) }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    if (await local.client.readContract({ ...now.member, functionName: 'editDigest', args: [0n, row, key, true, invite.deadline] }) !== bytesToHex(digest))
      throw new Error('The flat owner disagrees with the grant digest.')
    const proof = await recordStatelessThen(
      db, core, { kind: 'flat', signer: 'device', publicKey, type }, digest, { kind: 'flat-possession', chain: local.chain, detail: safe },
      records => possess(core, device, intent, records),
    )
    const answer = text(ANSWER, concatHex([stringToHex('WLA1'), toHex(request.kind, { size: 1 }), request.hash, publicKey, bytesToHex(proof)]))
    const value: JoinedKeys = { ...base, asked: { code: inviteText(invite), answer, registration: root.grantStamp(row, invite.head, key) } }
    assertUnlocked(db)
    await writeStrict(db, 'settings', [{ key: FLAT_VAULT_LOCK, value }])
    return joiningOf(core, local, value)
  })
}

/** Whether the wallet added this browser: `joined` once its key is on chain, from when it pays;
 * `stale` where the answered code can't be granted any more; else `waiting`. */
export async function checkJoin(env: Env, local: Local): Promise<'joined' | 'waiting' | 'stale'> {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const k = await savedKeys(env.db)
    if (!k || !('joined' in k)) throw new Error('This browser didn’t answer a wallet’s code.')
    if (!k.enrolling) return 'joined'
    if (!k.asked) return 'stale'
    const { asked, enrolling: _, ...joined } = k
    const invite = readInvite(asked.code)
    const { there, head, time } = await standing(local, invite, await walletOf(local, invite))
    if (there.stamp === asked.registration) {
      assertUnlocked(env.db)
      await writeStrict(env.db, 'settings', [{ key: FLAT_VAULT_LOCK, value: joined }])
      return 'joined'
    }
    return sameHead(head, invite.head) && invite.deadline >= time ? 'waiting' : 'stale'
  })
}

/** Forgets an answer that hasn't been granted, with its key. */
export function leaveJoin(env: Env) {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const k = await savedKeys(env.db)
    if (k && (!('joined' in k) || !k.enrolling)) throw new Refused(JOIN_REFUSED.taken)
    await remove(env.db, 'settings', FLAT_VAULT_LOCK)
  })
}
