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
import { D6_ABI } from '../src/lib/flat-d6'
import { flatDeadline } from '../src/lib/flat-deadline'
import { freeBlock, readDevices } from '../src/lib/flat-devices'
import { LEAN160_ID, LEAN160_PROFILE, LEAN160_PROOF_BYTES } from '../src/lib/flat-lean160'
import { DEVICE, FACTORY_ABI, OWNER_ABI, TEAM_ROW, addresses, blockRow, connectFlat } from '../src/lib/flat-owner'
import { voteEnvelope } from '../src/lib/flat-phone'
import { SAFE_ABI, contractSignature, execCalldata, safeTx } from '../src/lib/safe'
import { GUARDIAN_ROW, type ManagementAsk, type SignerRequest, checkReply, readReply, signerRequest } from '../src/lib/signer-request'
import { SAFE_141, initializer } from '../src/lib/solo'
import * as admin from '../src/wasm/admin.js'
import { directCore, wasm } from './flat-helpers'
import { paymentKey160, phoneReply } from './signer-phone'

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
    const edit = (target: bigint, next: ReturnType<typeof key>, until: bigint, grant: Hex, possession: Hex) =>
      local.send(owner, encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, target, next, { deadline: until, proof: grant }, possession, 0n] }))
    return { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit }
  } catch (e) {
    proc.kill()
    throw e
  }
}

anvil('changes the words, enrols a guardian and hands the wallet to a new phone, on chain', async () => {
  const { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit } = await launch()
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
    const rotate = signerRequest({ ...await by(genesis), kind: 'rotate', head: await head(0n), profile: F, deadline: until })
    const { material: second, proofs: [grant, possession] } = await wallet.answer(rotate)
    expect(wallet.warnings()).toContain('each network')
    await edit(0n, key(second!, 3), until, grant.proof, possession.proof)
    expect((await row(0n)).key.material).toBe(second)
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
  } finally {
    proc.kill()
  }
}, 180_000)

anvil('allows the leanSPHINCS:160-v1 type, pairs payment keys of it and pays with them, on chain', async () => {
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

    // Kind 01: the phone makes its key and proves possession, the words grant it. The member
    // doesn't allow the type yet, so it refuses the key.
    expect(await active()).toBe(false)
    const first = await grant(false)
    const install = (g: typeof first) => client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'edit',
      args: [0n, DEVICE, g.next, { deadline: g.until, proof: g.granted }, g.possession, 0n],
    })
    await expect(install(first)).rejects.toThrow('InvalidKey')

    // Kind 02: the words allow the type. The grant from before then holds as it is: allowing a
    // type changes nothing that a grant signs.
    const configured = await deadline()
    const allow = signerRequest({ ...await by(genesis), kind: 'configure', profile: L, enable: true, deadline: configured })
    const { proofs: [allowed] } = await wallet.answer(allow)
    const configure = encodeFunctionData({
      abi: D6_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: configured, proof: allowed.proof }, 0n],
    })
    await local.send(owner, configure)
    expect(await active()).toBe(true)
    // A type is allowed once.
    await expect(client.call({ account: local.account, to: owner, data: configure })).rejects.toThrow()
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

anvil('one request allows the leanSPHINCS:160-v1 type and pairs a key of it, on chain', async () => {
  const { proc, local, client, chain, wallet, genesis, owner, safe, head, row, plan, deadline, by, key, edit } = await launch()
  try {
    const active = () => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    /** Kind 01 for a key of the type on the phone, for the wallet's own Safe; with `allow`, the
     * words also sign the permission for the type, the reply's last proof. */
    const ask = async (retire: boolean, allow: boolean, until: bigint) => signerRequest({
      ...await by(genesis), kind: 'grant', holder: 'phone', profile: L, material: zeroHash, row: DEVICE,
      head: await head(1n), retire, allow, scope: safe, rights: 24, deadline: until,
    })
    /** The phone's reply, cut and checked by the browser (checkReply) before the contract sees it. */
    const answer = async (request: SignerRequest, sizes: number[]) => {
      const reply = wallet.reply(request)
      expect(reply.length).toBe(37 + 32 + sizes.reduce((a, b) => a + b, 0))
      const { material, proofs } = await checkReply(core, request, reply)
      expect(proofs.map(x => (x.proof.length - 2) / 2)).toEqual(sizes)
      return { material: material!, proofs: proofs.map(x => x.proof) }
    }
    const configure = (until: bigint, proof: Hex) => encodeFunctionData({
      abi: D6_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: until, proof }, 0n],
    })
    const pay = async (material: Hex) => {
      const before = await client.getBalance({ address: to })
      const nonce = await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
      const tx = safeTx({ to, value: 1n, data: '0x', nonce })
      const request = signerRequest({ chain, genesis, row: DEVICE, safe, key: material, profile: L, content: tx, plan: await plan(), stamp: (await row(DEVICE)).stamp })
      const { proofs: [{ proof }] } = await wallet.answer(request)
      await local.send(safe, execCalldata(tx, contractSignature(owner, voteEnvelope(DEVICE, safe, tx, proof))))
      expect(await client.getBalance({ address: to })).toBe(before + 1n)
    }

    // A new member allows its manager's type only, and takes no key of another.
    expect(await active()).toBe(false)
    const until = await deadline()
    const first = await answer(await ask(false, true, until), [4_660, LEAN160_PROOF_BYTES, 4_660])
    const [granted, possession, allowed] = first.proofs
    const next = key(first.material, 24, safe, LEAN160_ID)
    await expect(client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'edit',
      args: [0n, DEVICE, next, { deadline: until, proof: granted }, possession, 0n],
    })).rejects.toThrow('InvalidKey')
    // The grant's proof is no permission, and the permission holds for the grant's deadline only.
    await expect(client.call({ account: local.account, to: owner, data: configure(until, granted) })).rejects.toThrow()
    await expect(client.call({ account: local.account, to: owner, data: configure(until - 1n, allowed) })).rejects.toThrow()
    await local.send(owner, configure(until, allowed))
    expect(await active()).toBe(true)
    await edit(DEVICE, next, until, granted, possession)
    expect((await row(DEVICE)).key).toEqual(next)
    await pay(first.material)

    // A replacement that asks for both: the largest reply. The member allows the type by now,
    // and allows a type once, so that proof stays unused.
    const later = await deadline()
    const second = await answer(await ask(true, true, later), [4_660, LEAN160_PROOF_BYTES, 4_660, 4_660])
    const [granted2, possession2, retirement, allowed2] = second.proofs
    expect(second.material).not.toBe(first.material)
    await expect(client.simulateContract({
      account: local.account, address: owner, abi: EDIT_ABI, functionName: 'configure',
      args: [0n, LEAN160_PROFILE, true, { deadline: later, proof: allowed2 }, 0n],
    })).rejects.toThrow('Inactive')
    await local.send(owner, encodeFunctionData({ abi: OWNER_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline: later, proof: retirement }, 0n] }))
    // Only the retirement landed: the request without either, on the empty head, finds the same
    // key and gives the same two proofs.
    const plain = await answer(await ask(false, false, later), [4_660, LEAN160_PROOF_BYTES])
    expect(plain).toEqual({ material: second.material, proofs: [granted2, possession2] })
    const next2 = key(second.material, 24, safe, LEAN160_ID)
    await edit(DEVICE, next2, later, granted2, possession2)
    expect((await row(DEVICE)).key).toEqual(next2)
    await pay(second.material)
  } finally {
    proc.kill()
  }
}, 180_000)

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
    const { proofs: [granted, allowed] } = await wallet.answer(signerRequest({
      ...await by(genesis), kind: 'grant', holder: 'device', material: material!, retire: false, allow: true, ...place,
    }))
    const next = key(material!, 24, safe, LEAN160_ID)
    await local.send(owner, encodeFunctionData({
      abi: D6_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: until, proof: allowed.proof }, 0n],
    }))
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
    const active = () => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    /** A place for a key of the wallet's own Safe, or of another. */
    const at = async (target: bigint, scope = safe) =>
      ({ row: target, head: await head(1n), scope, rights: scope === safe ? 24 : 8, deadline: await deadline() })

    /** Another device's key at `target`: the device proves it holds it, and the phone grants it. */
    const addOther = async (fill: number, target: bigint, scope = safe, allow = false) => {
      const device = paymentKey160(wasm, fill)
      const place = { profile: L, ...await at(target, scope) }
      const enrol = signerRequest({ ...await by(genesis), kind: 'enrol', ...place })
      const { proofs: [possession] } = await checkReply(core, enrol, await phoneReply(core, enrol, [device], device.public, device.public))
      const { proofs: [granted, allowed] } = await wallet.answer(signerRequest({
        ...await by(genesis), kind: 'grant', holder: 'device', material: device.public, retire: false, allow, ...place,
      }))
      if (allow) await local.send(owner, encodeFunctionData({
        abi: D6_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: place.deadline, proof: allowed.proof }, 0n],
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
    expect(await active()).toBe(false)

    // A device with a key of type 4, which the same approval allows, and its key for a shared Safe;
    // then one in the last block. All pay in turn.
    const other = await addOther(21, second, safe, true)
    expect(await active()).toBe(true)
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
