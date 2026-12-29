// The signer app's own Rust core as three phones, against the real contracts on Anvil: the wallet's
// phone changes its recovery words, a guardian's phone enrols and releases, and a successor's phone
// takes the wallet over and pays from it. Every proof here is checked by the contract, not only
// against a digest computed beside it. A second wallet's phone holds payment keys of the
// leanSPHINCS:160-v1 type, whose proofs the browser's core checks before the contract does.
//
// It runs only where the phone was built for local chains beforehand:
//   cargo build --locked --release -p winterlock-admin-tool --example signer_phone \
//     --features winterlock-admin/flat-prototype
// and, like the other Anvil tests, where the contracts were built or FLAT_OWNER_TESTS=1.
// With PHONE_CORE_TESTS=1, as in CI, a missing phone fails the test where it would skip it.
import { spawnSync } from 'node:child_process'
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { type Address, type Hex, encodeFunctionData, getAddress, hexToBytes, parseAbi, toHex, zeroAddress, zeroHash } from 'viem'
import { afterAll, afterEach, beforeAll, expect, it, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { FLAT_DEPLOYER } from '../src/lib/flat-address'
import { NO_KEY } from '../src/lib/flat-bootstrap'
import { flatDeadline } from '../src/lib/flat-deadline'
import { freeBlock, readDevices } from '../src/lib/flat-devices'
import { LEAN160_ID, LEAN160_PROFILE, LEAN160_PROOF_BYTES } from '../src/lib/flat-lean160'
import { DEVICE, FACTORY_ABI, OWNER_ABI, TEAM_ROW, WORDS_ROW, addresses, blockRow, confirmEnrollment, connectFlat, context, flatPayment, preparePhoneEnrollment, readFlat, sendFlatBatch } from '../src/lib/flat-owner'
import { noManager, voteEnvelope } from '../src/lib/flat-phone'
import { askPhoneWords, readWords, sendWords } from '../src/lib/flat-words'
import { SAFE_ABI, contractSignature, encodeForCore, execCalldata, safeTx } from '../src/lib/safe'
import { exchanges } from '../src/lib/signer-exchange'
import { GUARDIAN_ROW, type ManagementAsk, type SignerRequest, checkReply, readReply, signerRequest } from '../src/lib/signer-request'
import { SAFE_141, initializer } from '../src/lib/solo'
import * as admin from '../src/wasm/admin.js'
import { directCore, freshDb, wasm } from './flat-helpers'
import { another } from './second-chain'
import { type TestKey, key160, paymentKey160, phoneReply } from './signer-phone'

const core = directCore()
const binary = fileURLToPath(new URL('../../target/release/examples/signer_phone', import.meta.url))
const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
const required = process.env.PHONE_CORE_TESTS === '1'
const anvil = it.skipIf(!required && (!existsSync(binary) || (!artifacts && process.env.FLAT_OWNER_TESTS !== '1')))
const F = 'leanSphincsF' as const
const L = 'leanSphincs160' as const
const profile = manifest.profiles.leanSphincsF.id as Hex
const to = getAddress('0x00000000000000000000000000000000000000ab')
const RESET_ABI = parseAbi([
  'struct Plan { uint64 era; uint128 row; bytes32 profile; bytes32 material; }',
  'struct Signed { uint64 deadline; bytes proof; }',
  'function era() view returns (uint64)',
  'function reset(uint128,Plan,Signed,Signed)',
])
/** With the owner's error, so that a simulated call names why it reverts. */
const RETIRE_ABI = parseAbi([
  'struct Signed { uint64 deadline; bytes proof; }',
  'function retireGroup(uint128,uint64,Signed,uint128)',
  'error InvalidProof()',
])
/** The owner's edit and configure with its errors, for the same. */
const EDIT_ABI = parseAbi([
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'struct Profile { address adapter; bytes32 runtime; address dependency; bytes32 dependencyRuntime; bytes32 parameters; bool oneTime; }',
  'struct Signed { uint64 deadline; bytes proof; }',
  'function edit(uint128,uint128,Key,Signed,bytes,uint128)',
  'function configure(uint128,Profile,bool,Signed,uint128)',
  'error InvalidKey()',
  'error InvalidProof()',
  'error Inactive()',
])
const folders: string[] = []

beforeAll(() => {
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
})
afterEach(() => {
  vi.unstubAllEnvs()
})
afterAll(() => {
  for (const dir of folders) rmSync(dir, { recursive: true, force: true })
})

/** A phone in a folder of its own. Each call restarts it, as closing the app does. */
function phone(mode: 'setup' | 'guardian') {
  const dir = mkdtempSync(join(tmpdir(), 'signer-phone-'))
  folders.push(dir)
  const run = (how: string, input = '') => spawnSync(binary, [how, dir], { input, encoding: 'utf8' })
  const read = (codes: string) => {
    const answer = new admin.Answer()
    for (const line of codes.trim().split('\n')) answer.take(line)
    return answer.bytes()
  }
  const show = (request: SignerRequest) => {
    const code = new admin.RequestCode(hexToBytes(request.bytes))
    return run('sign', Array.from({ length: code.parts() }, () => code.next()).join('\n'))
  }
  const made = run(mode)
  expect(made.stderr).toBe('')
  const code = read(made.stdout)
  expect(new TextDecoder().decode(code.subarray(0, 4))).toBe(mode === 'setup' ? 'WLS1' : 'WLG1')
  return {
    /** The key in its setup code. */
    key: toHex(code.subarray(4)),
    /** Approves a request: the reply's bytes. */
    reply(request: SignerRequest) {
      const { status, stdout, stderr } = show(request)
      expect(stderr).toBe('')
      expect(status).toBe(0)
      return read(stdout)
    },
    /** Approves a request. The reply's proofs are checked here before the contract sees them. */
    async answer(request: SignerRequest) {
      return checkReply(core, request, this.reply(request))
    },
    /** Why it refuses a request. */
    refusal(request: SignerRequest) {
      const { status, stdout, stderr } = show(request)
      expect([status, stdout]).toEqual([1, ''])
      return stderr.trim()
    },
    warnings: () => readFileSync(join(dir, 'warnings'), 'utf8'),
    /** The payment key that its words make, for whoever else has them: the first words', or the
     * `n`th's after a change. */
    words: (n = 1) => key160(wasm, readFileSync(join(dir, n > 1 ? `words-${n}` : 'words'))),
  }
}

/** A new wallet's phone, its member and its funded Safe on a local chain of its own, with what the
 * steps of a test read and send there. The test ends `proc`. */
async function launch() {
  expect(existsSync(binary), 'the phone is not built: see the cargo line at the top of this file').toBe(true)
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const chain = local.chain
    const wallet = phone('setup')
    const genesis = wallet.key
    const { owner, data, creation, safe } = await addresses(local, genesis)
    await local.send(FLAT_DEPLOYER, data)
    await local.send(SAFE_141.factory, encodeFunctionData({
      abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
    }))
    await local.send(safe, '0x', 10n ** 18n)

    const at = { address: owner, abi: OWNER_ABI } as const
    const head = (group: bigint) => client.readContract({ ...at, functionName: 'head', args: [group] })
    const row = (id: bigint) => client.readContract({ ...at, functionName: 'rowAt', args: [id] })
    const plan = () => client.readContract({ ...at, functionName: 'planHash' })
    const deadline = () => flatDeadline(client)
    /** What every management request names: the wallet, its plan, and the manager as the chain has it. */
    const by = async (signer: Hex, stamp?: Hex) =>
      ({ chain, genesis, plan: await plan(), stamp: stamp ?? (await row(0n)).stamp, signer: { profile: F, material: signer } })
    const key = (material: Hex, rights: number, scope: Address = zeroAddress, type: Hex = profile) =>
      ({ profile: type, material, scope, start: 0n, height: 0, rights })
    const editCall = (target: bigint, next: ReturnType<typeof key>, until: bigint, grant: Hex, possession: Hex) =>
      encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, target, next, { deadline: until, proof: grant }, possession, 0n] })
    const edit = (...args: Parameters<typeof editCall>) => local.send(owner, editCall(...args))
    /** Edits in one transaction, in their order. */
    const edits = (...calls: Parameters<typeof editCall>[]) =>
      sendFlatBatch(local, calls.map(args => ({ to: owner, value: 0n, data: editCall(...args) })))
    /** The words' own payment key, as their row keeps it. */
    const own = (material: Hex) => key(material, 8, safe, LEAN160_ID)
    /** One approval that pairs the phone and registers its words' own key, landed in one transaction. */
    const pairWithWords = async () => {
      const until = await deadline()
      const request = signerRequest({
        ...await by(genesis), kind: 'grant', holder: 'phone', profile: L, material: zeroHash, row: DEVICE,
        head: await head(1n), retire: false, words: await head(3n), scope: safe, rights: 24, deadline: until,
      })
      const reply = wallet.reply(request)
      expect(reply.length).toBe(23_045)
      const { material, words, proofs } = await checkReply(core, request, reply)
      await edits(
        [DEVICE, key(material!, 24, safe, LEAN160_ID), until, proofs[0].proof, proofs[1].proof],
        [WORDS_ROW, own(words!), until, proofs[2].proof, proofs[3].proof],
      )
      return words!
    }
    /** One wei from the Safe, signed with the key of words outside the phone, in the place `stamp` names. */
    const payByWords = async (by: TestKey, stamp: Hex) => {
      const nonce = await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
      const tx = safeTx({ to, value: 1n, data: '0x', nonce })
      const vote = { ctx: context(chain, owner, await plan(), WORDS_ROW, stamp), safe: hexToBytes(safe), message: false, payload: encodeForCore(tx) }
      const proof = by.sign('flatVoteDigest', vote, wasm.flat_vote_digest(vote.ctx, vote.safe, vote.message, vote.payload))
      const before = await client.getBalance({ address: to })
      await local.send(safe, execCalldata(tx, contractSignature(owner, voteEnvelope(WORDS_ROW, safe, tx, toHex(proof)))))
      expect(await client.getBalance({ address: to })).toBe(before + 1n)
    }
    return { own, pairWithWords, payByWords, edits, proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit }
  } catch (e) {
    proc.kill()
    throw e
  }
}

anvil('changes the words, enrols a guardian and hands the wallet to a new phone, on chain', async () => {
  const { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit, edits } = await launch()
  try {
    /** A payment key on `holder`'s phone for the wallet's own Safe, granted by the manager `signer`. */
    const pair = async (holder: ReturnType<typeof phone>, signer: Hex) => {
      const until = await deadline()
      const ask: ManagementAsk = {
        ...await by(signer), kind: 'grant', holder: 'phone', profile: F, material: zeroHash, row: DEVICE,
        head: await head(1n), retire: false, scope: safe, rights: 24, deadline: until,
      }
      const { material, proofs: [grant, possession] } = await holder.answer(signerRequest(ask))
      await edit(DEVICE, key(material!, 24, safe), until, grant.proof, possession.proof)
      return material!
    }
    /** One wei from the Safe at its next nonce, approved by `holder`'s payment key in the place
     * that `registered` names: the Safe's call, ready to send. */
    const payment = async (holder: ReturnType<typeof phone>, paymentKey: Hex, registered: { plan: Hex; stamp: Hex }) => {
      const nonce = await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
      const tx = safeTx({ to, value: 1n, data: '0x', nonce })
      const { proofs: [{ proof }] } = await holder.answer(signerRequest({ chain, genesis, row: DEVICE, safe, key: paymentKey, content: tx, ...registered }))
      return execCalldata(tx, contractSignature(owner, voteEnvelope(DEVICE, safe, tx, proof)))
    }
    const place = async () => ({ plan: await plan(), stamp: (await row(DEVICE)).stamp })
    const pay = async (holder: ReturnType<typeof phone>, paymentKey: Hex) => {
      const before = await client.getBalance({ address: to })
      await local.send(safe, await payment(holder, paymentKey, await place()))
      expect(await client.getBalance({ address: to })).toBe(before + 1n)
    }

    // The first words pair the phone and pay.
    const first = await pair(wallet, genesis)
    await pay(wallet, first)

    // Kind 03: new words. The old words grant, the new ones prove possession.
    const until = await deadline()
    const rotate = signerRequest({ ...await by(genesis), kind: 'rotate', head: await head(0n), profile: F, words: await head(3n), safe, deadline: until })
    const { material: second, words: own, proofs: [grant, possession, ownGrant, ownPossession] } = await wallet.answer(rotate)
    expect(wallet.warnings()).toContain('each network')
    await edits(
      [0n, key(second!, 3), until, grant.proof, possession.proof],
      [WORDS_ROW, key(own!, 8, safe, LEAN160_ID), until, ownGrant.proof, ownPossession.proof],
    )
    expect((await row(0n)).key.material).toBe(second)
    expect((await row(WORDS_ROW)).key).toMatchObject({ material: own, scope: safe, rights: 8 })
    // The payment key outlives the change, and the old words now sign nothing the chain takes.
    await pay(wallet, first)
    // The same retirement, signed by each set of words. The phone signs both: the old words are
    // still this wallet's on a network that hasn't changed. Only simulated, so nothing is retired.
    const stale = await deadline()
    const retirement = async (signer: Hex) => {
      const request = signerRequest({ ...await by(signer), kind: 'retire', group: 1n, epoch: 0n, deadline: stale })
      const { proofs: [{ proof }] } = await wallet.answer(request)
      return () => client.simulateContract({
        account: local.account, address: owner, abi: RETIRE_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline: stale, proof }, 0n],
      })
    }
    const byNew = await retirement(second!)
    const byOld = await retirement(genesis)
    await byNew()
    await expect(byOld()).rejects.toThrow('InvalidProof')

    // Kinds 01 and 05: the new words grant a guardian, whose own phone proves possession. Both
    // name the same deadline.
    const guardian = phone('guardian')
    const enrolled = await deadline()
    const empty = await head(2n)
    const admit = signerRequest({
      ...await by(second!), kind: 'grant', holder: 'guardian', profile: F, material: guardian.key, row: GUARDIAN_ROW,
      head: empty, retire: false, scope: zeroAddress, rights: 32, deadline: enrolled,
    })
    const possess = signerRequest({ ...await by(second!), kind: 'possess', head: empty, profile: F, material: guardian.key, deadline: enrolled })
    // Each phone signs only its own part.
    expect(guardian.refusal(admit)).toContain('guardian')
    expect(wallet.refusal(possess)).toContain('guardian')
    const { proofs: [admitted] } = await wallet.answer(admit)
    const { proofs: [possessed] } = await guardian.answer(possess)
    await edit(GUARDIAN_ROW, key(guardian.key, 32), enrolled, admitted.proof, possessed.proof)
    const guard = await row(GUARDIAN_ROW)
    expect(guard.key.material).toBe(guardian.key)

    // Kinds 06 and 07: the guardian releases to a new phone's key, and that phone accepts.
    const successor = phone('setup')
    const next = { era: 2n, row: 0n, profile, material: successor.key }
    const reset = { head: await head(2n), era: next.era, profile: F, material: successor.key }
    const released = await deadline()
    const release = signerRequest({ ...await by(guardian.key, guard.stamp), kind: 'release', ...reset, deadline: released })
    const accepted = released + 1n
    const accept = signerRequest({ ...await by(successor.key, guard.stamp), kind: 'accept', ...reset, deadline: accepted })
    expect(wallet.refusal(release)).toContain('guardian')
    expect(guardian.refusal(accept)).toContain('guardian')
    const { proofs: [let_go] } = await guardian.answer(release)
    expect(guardian.warnings()).toContain('compare the new key')
    const { proofs: [taken] } = await successor.answer(accept)
    const earlier = await place()
    await local.send(owner, encodeFunctionData({
      abi: RESET_ABI, functionName: 'reset',
      args: [GUARDIAN_ROW, next, { deadline: released, proof: let_go.proof }, { deadline: accepted, proof: taken.proof }],
    }))
    expect(await client.readContract({ address: owner, abi: RESET_ABI, functionName: 'era' })).toBe(2n)
    expect((await row(0n)).key.material).toBe(successor.key)
    expect(await plan()).not.toBe(earlier.plan)

    // The earlier payment key went with the reset. Its phone still signs in the place it knows,
    // as it did for the payment above, and the Safe passes on the owner's Forbidden() (0xee90c468):
    // the key's row is from before the reset.
    const outdated = await payment(wallet, first, earlier)
    await expect(client.call({ account: local.account, to: safe, data: outdated })).rejects.toThrow(/0xee90c468/)
    await expect(local.send(safe, outdated)).rejects.toThrow()

    // The successor's phone is now the wallet's phone: its words grant its own payment key, which pays.
    const fresh = await pair(successor, successor.key)
    expect(fresh).not.toBe(first)
    await pay(successor, fresh)

    // A recovery emptied the row of the words' key, and allows the new manager's key type only. So
    // one request asks for the key and for the permission of its type (kind 01, holder 4).
    const active = () => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    expect([await active(), (await row(WORDS_ROW)).stamp]).toEqual([false, zeroHash])
    const allowed = await deadline()
    const again = await successor.answer(signerRequest({
      ...await by(successor.key), kind: 'grant', holder: 'words', profile: L, material: zeroHash, row: WORDS_ROW,
      head: await head(3n), retire: false, allow: true, scope: safe, rights: 8, deadline: allowed,
    }))
    const [regranted, reproved, permission] = again.proofs.map(p => p.proof)
    expect([again.material, again.words]).toEqual([undefined, successor.words().public])
    const words = key(again.words!, 8, safe, LEAN160_ID)
    await expect(client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'edit',
      args: [0n, WORDS_ROW, words, { deadline: allowed, proof: regranted }, reproved, 0n],
    })).rejects.toThrow('InvalidKey')
    // The grant's proof is no permission, and the permission holds for the grant's deadline only, once.
    const configure = (until: bigint, proof: Hex) => client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: until, proof }, 0n],
    })
    await expect(configure(allowed, regranted)).rejects.toThrow()
    await expect(configure(allowed - 1n, permission)).rejects.toThrow()
    await local.send(owner, encodeFunctionData({ abi: EDIT_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: allowed, proof: permission }, 0n] }))
    expect(await active()).toBe(true)
    await expect(configure(allowed, permission)).rejects.toThrow('Inactive')
    await edit(WORDS_ROW, words, allowed, regranted, reproved)
    expect((await row(WORDS_ROW)).key).toEqual(words)
  } finally {
    proc.kill()
  }
}, 180_000)

anvil('pairs payment keys of the leanSPHINCS:160-v1 type and pays with them, on chain', async () => {
  const { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit } = await launch()
  try {
    const active = () => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    const place = async () => ({ plan: await plan(), stamp: (await row(DEVICE)).stamp })
    /** A key of the type on the phone for the wallet's own Safe, granted by the words; with
     * `retire`, in place of the keys before it. The reply's proofs are checked here (checkReply)
     * before the contract sees them. */
    const grant = async (retire: boolean) => {
      const until = await deadline()
      const request = signerRequest({
        ...await by(genesis), kind: 'grant', holder: 'phone', profile: L, material: zeroHash, row: DEVICE,
        head: await head(1n), retire, scope: safe, rights: 24, deadline: until,
      })
      const reply = wallet.reply(request)
      expect(readReply(request, reply).proofs.map(x => x.length)).toEqual([4_660, LEAN160_PROOF_BYTES, ...(retire ? [4_660] : [])])
      const { material, proofs } = await checkReply(core, request, reply)
      const [granted, possession, retirement] = proofs.map(x => x.proof)
      return { until, next: key(material!, 24, safe, LEAN160_ID), granted, possession, retirement }
    }
    /** One wei from the Safe at its next nonce, approved by the phone's key `paymentKey` in the
     * place that `registered` names: the transaction and the key's proof. */
    const vote = async (paymentKey: Hex, registered: { plan: Hex; stamp: Hex }) => {
      const nonce = await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
      const tx = safeTx({ to, value: 1n, data: '0x', nonce })
      const request = signerRequest({ chain, genesis, row: DEVICE, safe, key: paymentKey, profile: L, content: tx, ...registered })
      const { proofs: [checked] } = await wallet.answer(request)
      const proof = hexToBytes(checked.proof)
      expect(proof.length).toBe(LEAN160_PROOF_BYTES)
      return { tx, proof }
    }
    const call = (tx: Parameters<typeof execCalldata>[0], proof: Uint8Array) => execCalldata(tx, contractSignature(owner, voteEnvelope(DEVICE, safe, tx, toHex(proof))))
    const pay = async (paymentKey: Hex) => {
      const before = await client.getBalance({ address: to })
      const { tx, proof } = await vote(paymentKey, await place())
      await local.send(safe, call(tx, proof))
      expect(await client.getBalance({ address: to })).toBe(before + 1n)
    }

    // Kind 01: the phone makes its key and proves possession, the words grant it.
    expect(await active()).toBe(true)
    const first = await grant(false)
    const install = (g: typeof first) => client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'edit',
      args: [0n, DEVICE, g.next, { deadline: g.until, proof: g.granted }, g.possession, 0n],
    })
    // A grant whose possession proof is damaged, or is the words' own proof, is refused.
    const damaged = hexToBytes(first.possession)
    damaged[damaged.length - 1] ^= 1
    await expect(install({ ...first, possession: toHex(damaged) })).rejects.toThrow('InvalidProof')
    await expect(install({ ...first, possession: first.granted })).rejects.toThrow()
    await edit(DEVICE, first.next, first.until, first.granted, first.possession)
    expect((await row(DEVICE)).key).toEqual(first.next)

    // Kind 10: the key pays, twice, the phone restarted in between. Each payment is one of the
    // key's signatures, which the phone counts.
    await pay(first.next.material)
    await pay(first.next.material)
    // The Safe refuses a payment whose proof is damaged, and one whose proof is for another payment.
    const { tx, proof } = await vote(first.next.material, await place())
    const bad = proof.slice()
    bad[bad.length - 1] ^= 1
    await expect(client.call({ account: local.account, to: safe, data: call(tx, bad) })).rejects.toThrow()
    await expect(client.call({ account: local.account, to: safe, data: call({ ...tx, value: 2n }, proof) })).rejects.toThrow()
    // Asked again for the same payment, the phone answers with the same proof.
    expect(toHex((await vote(first.next.material, await place())).proof)).toBe(toHex(proof))
    await local.send(safe, call(tx, proof))

    // Kind 01 with a retirement: a second key of the type on the same phone replaces the first.
    const earlier = await place()
    const second = await grant(true)
    expect(second.next.material).not.toBe(first.next.material)
    await local.send(owner, encodeFunctionData({
      abi: OWNER_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline: second.until, proof: second.retirement }, 0n],
    }))
    expect((await row(DEVICE)).stamp).toBe(zeroHash)
    await edit(DEVICE, second.next, second.until, second.granted, second.possession)
    expect((await row(DEVICE)).key).toEqual(second.next)
    await pay(second.next.material)
    // The first key went with the retirement. Its phone still signs in the place it knows, and
    // the Safe passes on the owner's InvalidProof() (0x09bde339): the row holds the second key.
    const outdated = await vote(first.next.material, earlier)
    await expect(client.call({ account: local.account, to: safe, data: call(outdated.tx, outdated.proof) })).rejects.toThrow(/0x09bde339/)
    expect(await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })).toBe(4n)
  } finally {
    proc.kill()
  }
}, 180_000)

anvil('one approval pairs the phone and registers its words’ own key, which ends with the words, on chain', async () => {
  const { proc, wallet, genesis, safe, head, row, deadline, by, key, edits, own, pairWithWords, payByWords: pay } = await launch()
  try {
    const words = await pairWithWords()
    // Another wallet with the same words makes the same key, and pays with it.
    const old = wallet.words()
    expect([words, (await row(WORDS_ROW)).key]).toEqual([old.public, own(old.public)])
    const before = (await row(WORDS_ROW)).stamp
    await pay(old, before)

    // Kind 03: one approval changes the words and their key. The first edit alone would leave the
    // old words' key paying, so both go in one transaction, and the second holds only after the first.
    const later = await deadline()
    const change = await wallet.answer(signerRequest({
      ...await by(genesis), kind: 'rotate', head: await head(0n), profile: F, words: await head(3n), safe, deadline: later,
    }))
    const [grant, possession, ownGrant, ownPossession] = change.proofs.map(p => p.proof)
    const next = wallet.words(2)
    expect([change.words, next.public === old.public]).toEqual([next.public, false])
    const both = [
      [0n, key(change.material!, 3), later, grant, possession],
      [WORDS_ROW, own(next.public), later, ownGrant, ownPossession],
    ] as const
    await expect(edits([...both[1]])).rejects.toThrow()
    await edits([...both[0]], [...both[1]])
    expect((await row(WORDS_ROW)).key).toEqual(own(next.public))
    const after = (await row(WORDS_ROW)).stamp
    for (const stamp of [before, after]) await expect(pay(old, stamp)).rejects.toThrow()
    await pay(next, after)
  } finally {
    proc.kill()
  }
}, 180_000)

anvil('removing every device leaves the words’ key, and a change that landed in part is finished by another approval, on chain', async () => {
  const { proc, local, wallet, genesis, owner, safe, head, row, deadline, by, key, edits, own, pairWithWords, payByWords: pay } = await launch()
  try {
    await pairWithWords()
    const old = wallet.words()
    const before = (await row(WORDS_ROW)).stamp

    // Kind 04 for group 1 ends every device's keys. The words' key is in a group of its own.
    const until = await deadline()
    const { proofs: [{ proof }] } = await wallet.answer(signerRequest({ ...await by(genesis), kind: 'retire', group: 1n, epoch: 0n, deadline: until }))
    await local.send(owner, encodeFunctionData({ abi: RETIRE_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline: until, proof }, 0n] }))
    expect((await row(DEVICE)).stamp).toBe(zeroHash)
    await pay(old, before)

    // Of kind 03's two edits only the manager's lands. The old words then sign nothing as a
    // manager, but their payment key still pays: the reason for one transaction, and for a look
    // at the row on each network afterwards.
    const later = await deadline()
    const change = await wallet.answer(signerRequest({
      ...await by(genesis), kind: 'rotate', head: await head(0n), profile: F, words: await head(3n), safe, deadline: later,
    }))
    const [grant, possession, ownGrant, ownPossession] = change.proofs.map(p => p.proof)
    await edits([0n, key(change.material!, 3), later, grant, possession])
    await pay(old, before)

    // The row holds an older key, so the new manager is asked for the words' key by itself.
    const last = await deadline()
    const again = await wallet.answer(signerRequest({
      ...await by(change.material!), kind: 'grant', holder: 'words', profile: L, material: zeroHash, row: WORDS_ROW,
      head: await head(3n), retire: false, scope: safe, rights: 8, deadline: last,
    }))
    const next = wallet.words(2)
    expect([again.words, change.words]).toEqual([next.public, next.public])
    await edits([WORDS_ROW, own(next.public), last, again.proofs[0].proof, again.proofs[1].proof])
    const after = (await row(WORDS_ROW)).stamp
    for (const stamp of [before, after]) await expect(pay(old, stamp)).rejects.toThrow()
    await pay(next, after)
    // The change's second edit can't land any more: it was signed on the head before this one.
    await expect(edits([WORDS_ROW, own(next.public), later, ownGrant, ownPossession])).rejects.toThrow()
    expect((await row(WORDS_ROW)).stamp).toBe(after)
  } finally {
    proc.kill()
  }
}, 180_000)

// The app's own way (flat-words.ts): one approval per network, the second one with the words that the
// first made, and on the second network the member is created with them.
anvil('the phone changes its words in the app, on a second network too', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const [here, there] = [await connectFlat(url), await another()]
    const networks = [here, there].map(local => ({ chain: local.chain, local }))
    const wallet = phone('setup')
    const { db } = await freshDb()
    const env = { db, core }
    exchanges.set(db, ({ request }) => wallet.answer(request))
    const { owner, safe } = await confirmEnrollment(env, noManager, here, await preparePhoneEnrollment(env, here, wallet.key), undefined, L)
    await here.send(safe, '0x', 10n ** 18n)
    const rows = (local: typeof here) => Promise.all([0n, WORDS_ROW].map(async row =>
      (await local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })).key.material))
    const change = async () => {
      let read = await readWords(env, networks)
      for (const { chain } of networks) read = await askPhoneWords(env, read, chain)
      return sendWords(env, networks, () => {})
    }
    for (const n of [2, 3]) {
      const others = { guardian: false, unknown: 0 }
      expect(await change()).toEqual([{ chain: 31337, state: 'new', others }, { chain: 31338, state: 'new', others }])
      const [first, second] = [await rows(here), await rows(there)]
      expect(second).toEqual(first)
      expect(first[1]).toBe(wallet.words(n).public)
      expect(first[0]).not.toBe(wallet.key)
    }
    // the phone's own payment key is as it was, and pays
    const { nonce } = await readFlat(env, here)
    await flatPayment(env, here, { kind: 'eth', nonce, to, value: 7n })
    expect(await here.client.getBalance({ address: to })).toBe(7n)
    db.close()
  } finally {
    proc.kill()
  }
}, 240_000)

anvil('a device without the words makes a key, and the phone with the words grants it, on chain', async () => {
  const { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit } = await launch()
  try {
    // The device here is a throwaway key: a phone has the words, and refuses the device's request.
    const device = paymentKey160(wasm, 21)
    const until = await deadline()
    const place = { profile: L, row: DEVICE, head: await head(1n), scope: safe, rights: 24, deadline: until }
    const enrol = signerRequest({ ...await by(genesis), kind: 'enrol', ...place })
    expect(() => wallet.reply(enrol)).toThrow()
    const { material, proofs: [possession] } = await checkReply(core, enrol, await phoneReply(core, enrol, [device], device.public, device.public))
    const { proofs: [granted] } = await wallet.answer(signerRequest({
      ...await by(genesis), kind: 'grant', holder: 'device', material: material!, retire: false, ...place,
    }))
    const next = key(material!, 24, safe, LEAN160_ID)
    // Neither proof does it alone.
    const install = (grant: Hex, held: Hex) => client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'edit',
      args: [0n, DEVICE, next, { deadline: until, proof: grant }, held, 0n],
    })
    await expect(install(possession.proof, possession.proof)).rejects.toThrow()
    await expect(install(granted.proof, granted.proof)).rejects.toThrow()
    await edit(DEVICE, next, until, granted.proof, possession.proof)
    const { key: installed, stamp } = await row(DEVICE)
    expect(installed).toEqual(next)

    // The device pays, on the request a phone would get for its own key.
    const tx = safeTx({ to, value: 1n, data: '0x', nonce: 0n })
    const request = signerRequest({ chain, genesis, row: DEVICE, safe, key: material!, profile: L, content: tx, plan: await plan(), stamp })
    const { proofs: [{ proof }] } = await checkReply(core, request, await phoneReply(core, request, [device]))
    const before = await client.getBalance({ address: to })
    await local.send(safe, execCalldata(tx, contractSignature(owner, voteEnvelope(DEVICE, safe, tx, proof))))
    expect(await client.getBalance({ address: to })).toBe(before + 1n)
  } finally {
    proc.kill()
  }
}, 180_000)

anvil('several devices pay from one wallet, and one is removed with its shared Safe’s key, on chain', async () => {
  const { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit } = await launch()
  try {
    const shared = getAddress('0x5afe5afe5afe5afe5afe5afe5afe5afe5afe5afe')
    const [second, last] = [blockRow(1), blockRow(15)]
    /** A place for a key of the wallet's own Safe, or of another. */
    const at = async (target: bigint, scope = safe) =>
      ({ row: target, head: await head(1n), scope, rights: scope === safe ? 24 : 8, deadline: await deadline() })

    /** Another device's key at `target`: the device proves it holds it, and the phone grants it. */
    const addOther = async (fill: number, target: bigint, scope = safe) => {
      const device = paymentKey160(wasm, fill)
      const place = { profile: L, ...await at(target, scope) }
      const enrol = signerRequest({ ...await by(genesis), kind: 'enrol', ...place })
      const { proofs: [possession] } = await checkReply(core, enrol, await phoneReply(core, enrol, [device], device.public, device.public))
      const { proofs: [granted] } = await wallet.answer(signerRequest({
        ...await by(genesis), kind: 'grant', holder: 'device', material: device.public, retire: false, ...place,
      }))
      await edit(target, key(device.public, place.rights, scope, LEAN160_ID), place.deadline, granted.proof, possession.proof)
      return device
    }
    /** The phone's own key at `target`. */
    const addPhone = async (type: typeof F | typeof L, target: bigint) => {
      const place = { profile: type, ...await at(target) }
      const { material, proofs: [granted, possession] } = await wallet.answer(signerRequest({
        ...await by(genesis), kind: 'grant', holder: 'phone', material: zeroHash, retire: false, ...place,
      }))
      await edit(target, key(material!, 24, safe, type === L ? LEAN160_ID : profile), place.deadline, granted.proof, possession.proof)
      return material!
    }
    /** One wei from the Safe at its next nonce by the key at `target`: `device`'s, or the phone's. */
    const payment = async (target: bigint, type: typeof F | typeof L, material: Hex, device?: ReturnType<typeof paymentKey160>, stamp?: Hex) => {
      const nonce = await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
      const tx = safeTx({ to, value: 1n, data: '0x', nonce })
      const request = signerRequest({ chain, genesis, row: target, safe, key: material, profile: type, content: tx, plan: await plan(), stamp: stamp ?? (await row(target)).stamp })
      const { proofs: [{ proof }] } = device ? await checkReply(core, request, await phoneReply(core, request, [device])) : await wallet.answer(request)
      return execCalldata(tx, contractSignature(owner, voteEnvelope(target, safe, tx, proof)))
    }
    const pays = async (data: Hex) => {
      const before = await client.getBalance({ address: to })
      await local.send(safe, data)
      expect(await client.getBalance({ address: to })).toBe(before + 1n)
    }
    const devices = async () => (await readDevices(local, owner)).map(d => [d.block, ...d.keys.map(k => k.material)])

    // a wallet of the first key type, paid from by its phone
    const mine = await addPhone(F, DEVICE)
    await pays(await payment(DEVICE, F, mine))

    // A device with a key of type 4, and its key for a shared Safe; then one in the last block. All
    // pay in turn.
    const other = await addOther(21, second)
    const team = await addOther(22, second + (TEAM_ROW - DEVICE), shared)
    const third = await addOther(23, last)
    await pays(await payment(second, L, other.public, other))
    await pays(await payment(DEVICE, F, mine))
    await pays(await payment(last, L, third.public, third))
    expect(await devices()).toEqual([[0, mine], [1, other.public, team.public], [15, third.public]])

    // The second device is removed with both of its keys, by one request.
    const { stamp } = await row(second)
    const { keys } = (await readDevices(local, owner))[1]
    const until = await deadline()
    const { proofs } = await wallet.answer(signerRequest({ ...await by(genesis), kind: 'remove', head: await head(1n), keys, deadline: until }))
    const clear = (target: bigint, proof: Hex) => client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'edit', args: [0n, target, NO_KEY, { deadline: until, proof }, '0x', 0n],
    })
    // not in another order, and not another device's
    await expect(clear(keys[1].row, proofs[1].proof)).rejects.toThrow('InvalidProof')
    await expect(clear(last, proofs[0].proof)).rejects.toThrow('InvalidProof')
    await edit(keys[0].row, NO_KEY, until, proofs[0].proof, '0x')
    // half removed, it can't pay from the wallet's own Safe any more, but is still in the list
    expect(await devices()).toEqual([[0, mine], [1, team.public], [15, third.public]])
    const lost = await payment(second, L, other.public, other, stamp)
    await expect(client.call({ account: local.account, to: safe, data: lost })).rejects.toThrow()
    await edit(keys[1].row, NO_KEY, until, proofs[1].proof, '0x')
    expect(await devices()).toEqual([[0, mine], [15, third.public]])
    await pays(await payment(DEVICE, F, mine))
    await pays(await payment(last, L, third.public, third))

    // the phone takes the free block too, with a key of type 4 beside its first one
    expect(freeBlock(await readDevices(local, owner))).toBe(1)
    const newer = await addPhone(L, second)
    await pays(await payment(second, L, newer))
    await pays(await payment(DEVICE, F, mine))
  } finally {
    proc.kill()
  }
}, 180_000)
