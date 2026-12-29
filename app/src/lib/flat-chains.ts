// Two local chains share one sealed intent. Derive progress from actual
// registrations on each chain. No step number appears in a signed request.
import {
  type Address, type Hex, encodeAbiParameters, encodeFunctionData, getAddress,
  hexToBytes, parseAbi, parseAbiParameters, toHex, zeroAddress, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { FLAT_DEPLOYER, flatMember } from './flat-address'
import { get, writeStrict } from './db'
import { EVM } from './derivation'
import { LEAN160_ID } from './flat-lean160'
import { EMPTY_HEAD, INITIAL_ERA, RECOVERY_ERA, flatBootstrap, flatRecovery, flatRotation, writeDigest } from './flat-bootstrap'
import { blockTime, flatDeadline, parseDeadline } from './flat-deadline'
import {
  DEVICE, FACTORY_ABI, FLAT_VAULT_LOCK, OWNER_ABI, type Env, type Local, addresses, checkedCode, checkedMember,
  connectFlat, context, readSafe,
} from './flat-owner'
import { type Core, recordStatelessThen } from './keylog'
import { historyFloor } from './flat-chain-params'
import { type BlockRange, readChainLogs } from './log-range'
import { cancelTx, contractSignature, encodeForCore, execCalldata } from './safe'
import { type Sealed, assertUnlocked, keyOf, openRecord } from './sealed'
import { SAFE_141, initializer } from './solo'

const abi = parseAbi([
  'struct Profile { address adapter; bytes32 runtime; address dependency; bytes32 dependencyRuntime; bytes32 parameters; bool oneTime; }',
  'struct Plan { uint64 era; uint128 row; bytes32 profile; bytes32 material; }',
  'struct Signed { uint64 deadline; bytes proof; }',
  'function era() view returns (uint64)',
  'function retired(bytes32) view returns (bool)',
  'function configureDigest(uint128,bytes32,bool,uint64) view returns (bytes32)',
  'function configure(uint128,Profile,bool,Signed,uint128)',
  'function resetDigest(uint128,Plan,bool,uint64) view returns (bytes32)',
  'function reset(uint128,Plan,Signed,Signed)',
  'event Configured(bytes32 indexed id,bool enabled)',
])
const SETTING = 'flat-chains.v1'
const GUARDIAN = 2n << 64n
const F = manifest.profiles.leanSphincsF.id as Hex
const ORIGINAL = manifest.profiles.leanSphincsOriginal.id as Hex
const chains = [31337, 31338] as const
type Chain = typeof chains[number]
type Pair = { seed?: Hex; publicKey: Hex }
const stages = ['empty', 'owner', 'ready', 'enabled', 'changed', 'retired', 'rotated', 'enrolled', 'reset', 'recovered'] as const
type Stage = typeof stages[number]
type Goal = 'ready' | 'rotated' | 'enrolled' | 'recovered'
const earlier = (a: Stage, b: Stage) => stages.indexOf(a) < stages.indexOf(b)
const changes = [
  'Deploy owner', 'Create Safe', 'Enable original leanSphincs', 'Replace manager',
  'Retire leanSphincsF', 'Authorize payment device', 'Enroll recovery authority',
  'Reset with successor consent', 'Authorize fresh payment device',
]
type Observation = {
  stage: Stage; block: string; manager?: Hex; guardian?: Hex; device?: Hex; era?: string
  f: 'active' | 'retired' | 'absent'; original: boolean; nonce?: string
}
interface Wallet {
  owner: Address
  safe?: Address
  manager: Hex
  seed?: Hex
  rotated: Pair
  device: Pair
  guardian?: Hex
  successor?: Pair
  fresh?: Pair
  goal: Goal
  seen: Partial<Record<Chain, Observation>>
}
// The guardian signs the deadline named in its request and returns it.
type Approval = { chain: Chain; deadline: string; digest: Hex; proof: Hex }
export type Action = 'discover' | 'check' | 'setup' | 'rotate' | 'resume' | 'enroll' | 'recover' | 'apply' | 'simulate'
type View = { chain: Chain; state?: Observation; error?: string; simulated?: boolean; remaining: string[] }
export type Report = {
  owner: Address; safe?: Address; goal: Goal; guardian?: Hex; successor?: Hex
  publicOnly: boolean; views: View[]; complete: boolean; request?: string; resetChains: Chain[]
}

async function pair(core: Core): Promise<Pair> {
  const seed = crypto.getRandomValues(new Uint8Array(32))
  try {
    return { seed: toHex(seed), publicKey: toHex(await core.call<Uint8Array>('flatOriginalKey', { seed })) }
  } finally { seed.fill(0) }
}

// Reconstruct only public credentials. Require the exact fixture history
// and address before recording an identity in a fresh vault. A second,
// unreachable chain must independently pass the same checks before reset.
async function discover(urls: readonly string[], input: string): Promise<Wallet> {
  const owner = getAddress(input.trim())
  for (const [i, chain] of chains.entries()) {
    const local = await connectFlat(urls[i]).catch(() => undefined)
    if (!local || local.chain !== chain || local.relayer) continue
    // From the shared contracts' deployment: no owner is older.
    const floor = historyFloor(chain)
    const edits = await readChainLogs(chain, range => local.client.getContractEvents({
      address: owner, abi: OWNER_ABI, eventName: 'Written', strict: true, ...range,
    }), { fromBlock: floor, toBlock: await local.client.getBlockNumber(), floor })
    if (!edits.length) continue
    if (edits.length !== 4) throw new Error('Expected an enrolled identity before its first recovery.')
    const [manager, rotated, device, guardian] = edits.map(e => e.args.key.material)
    if (flatMember(manager).owner !== owner) throw new Error('Unexpected signing identity.')
    const w: Wallet = {
      owner, manager, rotated: { publicKey: rotated }, device: { publicKey: device },
      guardian, goal: 'enrolled', seen: {},
    }
    const s = await inspect(local, w)
    if (s.state.stage !== 'enrolled') throw new Error('No enrolled recovery authority.')
    w.safe = s.safe
    w.seen[chain] = s.state
    return w
  }
  throw new Error('No enrolled identity found on the reachable local chains.')
}

async function load({ db, core }: Env, member: Core, action: Action, urls: readonly string[], input: string): Promise<Wallet> {
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  if (await get(db, 'settings', 'flat-phone.v1')) throw new Error('Use a separate Android Signer profile.')
  if (await get(db, 'settings', 'flat-guardian.v1')) throw new Error('Keep the guardian in a separate vault.')
  const raw = await get<{ key: string; value?: Wallet; sealed?: Sealed }>(db, 'settings', SETTING)
  if (raw) {
    if (action === 'discover') throw new Error('Use an empty profile for recovery.')
    if (!raw.sealed || 'value' in raw) throw new Error('Invalid chain wallet seal.')
    const { value } = await openRecord(db, 'settings', raw)
    if (!value || flatMember(value.manager).owner !== value.owner) throw new Error('Invalid chain wallet.')
    return value
  }
  if (action === 'discover') {
    const value = await discover(urls, input)
    await writeStrict(db, 'settings', [{ key: SETTING, value }], 'add')
    return value
  }
  if (action !== 'setup') throw new Error('Set up the two-chain wallet first.')
  const seed = crypto.getRandomValues(new Uint8Array(16))
  const manager = toHex(await member.call<Uint8Array>('openFlatManager', { seed, derivation: EVM }))
  const wallet: Wallet = {
    manager, seed: toHex(seed), owner: flatMember(manager).owner, goal: 'ready', seen: {},
    rotated: await pair(core), device: await pair(core),
  }
  seed.fill(0)
  await writeStrict(db, 'settings', [{ key: SETTING, value: wallet }], 'add')
  return wallet
}

const credential = (material: Hex, rights: number, scope = zeroAddress as Address) =>
  ({ profile: ORIGINAL, material, scope, start: 0n, height: 0, rights })

async function inspect(local: Local, w: Wallet) {
  const { client, chain } = local
  const { owner, safe, creation, data } = await addresses(local, w.manager, false)
  if (w.safe && w.safe !== safe) throw new Error('The Safe address differs across chains.')
  const blockNumber = await client.getBlockNumber()
  const block = String(blockNumber)
  const [code, proxy] = await Promise.all([owner, safe].map(address => client.getCode({ address, blockNumber })))
  if (!code) {
    if (proxy) throw new Error('The Safe has no deployed signing identity.')
    return { state: { stage: 'empty', block, f: 'absent', original: false } as Observation, safe, data, creation }
  }
  await checkedMember(local, owner, w.manager, blockNumber)
  const at = { address: owner, abi: OWNER_ABI, blockNumber }
  const read = { ...at, abi }
  const row = (id: bigint) => client.readContract({ ...at, functionName: 'rowAt', args: [id] })
  const head = (id: bigint) => client.readContract({ ...at, functionName: 'head', args: [id] })
  const active = (id: Hex) => client.readContract({ ...at, functionName: 'active', args: [id] })
  const floor = historyFloor(chain)
  const logs = <T>(read: (range: BlockRange) => Promise<readonly T[]>) =>
    readChainLogs(chain, read, { fromBlock: floor, toBlock: blockNumber, floor })
  const [era, plan, manager, device, guardian, h0, h1, h2, f, original, retired, wallet, edits, configurations, groups] = await Promise.all([
    client.readContract({ ...read, functionName: 'era' }),
    client.readContract({ ...at, functionName: 'planHash' }),
    row(0n), row(DEVICE), row(GUARDIAN), head(0n), head(1n), head(2n), active(F), active(ORIGINAL),
    client.readContract({ ...read, functionName: 'retired', args: [F] }),
    proxy && readSafe(local, safe, owner, blockNumber),
    logs(range => client.getContractEvents({ address: owner, abi: OWNER_ABI, eventName: 'Written', strict: true, ...range })),
    logs(range => client.getContractEvents({ address: owner, abi, eventName: 'Configured', strict: true, ...range })),
    logs(range => client.getContractEvents({ address: owner, abi: OWNER_ABI, eventName: 'GroupRetired', ...range })),
  ])
  const initial = flatBootstrap(chain, owner, F, w.manager)
  const rotation = flatRotation(chain, owner, F, w.manager, ORIGINAL, w.rotated.publicKey)
  const guardianKey = credential(w.guardian ?? zeroHash, 32)
  const guard = rotation.grantStamp(GUARDIAN, EMPTY_HEAD, guardianKey)
  const recovered = era === RECOVERY_ERA
  const changed = manager.stamp === rotation.stamp
  const root = recovered ? flatRecovery(chain, owner, ORIGINAL, w.successor?.publicKey ?? zeroHash, guard)
    : changed ? rotation : initial
  const paid = device.stamp !== zeroHash
  const enrolled = guardian.stamp !== zeroHash
  const paymentKey = credential((recovered ? w.fresh : w.device)?.publicKey ?? zeroHash, 8, safe)
  const matches = (h: typeof h0, used: boolean, id: bigint, key: typeof paymentKey) =>
    h.epoch === 0n && h.writes === (used ? 1n : 0n) && h.digest === (used ? writeDigest(id, EMPTY_HEAD, key) : zeroHash)
  // Reject extra rows and profiles, including historical changes outside the
  // fixture. Check the exact stamp of every write across the reset as well.
  const stamps = [initial.stamp, rotation.stamp, rotation.grantStamp(DEVICE, EMPTY_HEAD, credential(w.device.publicKey, 8, safe)),
    guard, root.stamp, root.grantStamp(DEVICE, EMPTY_HEAD, paymentKey)]
  // a member allows F and leanSPHINCS:160-v1 from its creation
  const config = [F, LEAN160_ID, ORIGINAL, F, ORIGINAL]
  if ((era !== INITIAL_ERA && !recovered) || plan !== root.plan || manager.stamp !== root.stamp ||
      h0.digest !== root.head.digest || h0.epoch !== 0n || h0.writes !== root.head.writes ||
      !matches(h1, paid, DEVICE, paymentKey) || !matches(h2, enrolled, GUARDIAN, guardianKey) ||
      (paid && (!retired || device.stamp !== root.grantStamp(DEVICE, EMPTY_HEAD, paymentKey))) ||
      (enrolled && (!paid || !w.guardian || guardian.stamp !== guard || recovered)) ||
      (recovered && (!w.guardian || !w.successor || !w.fresh || !retired)) ||
      (retired && !changed && !recovered) || ((changed || retired) && !original) ||
      f === retired || (!proxy && original) || groups.length ||
      edits.length !== (recovered ? 5 : 1 + Number(changed) + Number(enrolled)) + Number(paid) ||
      edits.some((e, i) => e.args.stamp !== stamps[i]) ||
      configurations.length !== 2 + Number(original) + Number(retired) + Number(recovered) ||
      configurations.some((e, i) => e.args.id !== config[i] || e.args.enabled !== (i !== 3)))
    throw new Error('Unexpected authority or verifier history. Reconciliation stopped.')
  const stage = recovered ? paid ? 'recovered' : 'reset'
    : enrolled ? 'enrolled' : paid ? 'rotated' : retired ? 'retired' : changed ? 'changed'
    : original ? 'enabled' : proxy ? 'ready' : 'owner'
  const state: Observation = {
    stage, block, manager: manager.key.material, guardian: enrolled ? guardian.key.material : undefined,
    device: paid ? device.key.material : undefined, era: String(era), nonce: wallet?.nonce.toString(),
    f: retired ? 'retired' : 'active', original,
  }
  return { state, safe, data, creation, live: { at, read, root, h0, h2, guard, device, guardianKey, rotation } }
}
type Snapshot = Awaited<ReturnType<typeof inspect>>

// Each request names a deadline from this chain's latest block. Unchanged
// chain state repeats the same request, so a retry signs nothing new.
async function request(local: Local, w: Wallet, chain: Chain, s: Snapshot) {
  if (!s.live || !w.guardian) return
  const { root, guard } = s.live
  const deadline = String(await flatDeadline(local.client, BigInt(s.state.block)))
  const fields = { chain, owner: w.owner, plan: root.plan, manager: w.manager, rotated: w.rotated.publicKey, guardian: w.guardian, deadline }
  if (s.state.stage === 'rotated' && w.goal === 'enrolled')
    return { ...fields, kind: 'enroll', stamp: root.stamp }
  if (s.state.stage === 'enrolled' && w.goal === 'recovered')
    return { ...fields, kind: 'release', stamp: guard, successor: w.successor!.publicKey, nextEra: String(RECOVERY_ERA) }
}

function originalKey(pair: Pair) {
  if (!pair.seed) throw new Error('The previous key is unavailable.')
  return { seed: hexToBytes(pair.seed), publicKey: hexToBytes(pair.publicKey) }
}

// Simulate only. Keeping the nonce unchanged lets tests isolate rejection
// of the previous payment authority from the Safe's ordinary replay check.
async function simulate({ db, core }: Env, local: Local, w: Wallet, s: Snapshot) {
  const { safe, live, state } = s
  if (!live || !state.device) throw new Error('No current payment device.')
  const pair = state.stage === 'recovered' ? w.fresh! : w.device
  const tx = cancelTx(safe, BigInt(state.nonce!))
  const ctx = context(local.chain, w.owner, live.root.plan, DEVICE, live.device.stamp)
  const intent = { ctx, safe: hexToBytes(safe), message: false, payload: encodeForCore(tx) }
  const digest = await core.call<Uint8Array>('flatVoteDigest', intent)
  const envelope = await recordStatelessThen(db, core, { kind: 'flat', signer: 'device', publicKey: pair.publicKey },
    digest, { kind: 'flat-payment', chain: local.chain, detail: safe },
    records => core.call<Uint8Array>('flatOriginalVote', { ...originalKey(pair), ...intent, records }))
  const data = execCalldata(tx, contractSignature(w.owner, envelope))
  const result = await local.client.call({ account: local.account, to: safe, data })
  if (result.data !== toHex(1, { size: 32 })) throw new Error('Safe simulation failed.')
}

async function advance({ db, core }: Env, member: Core, local: Local, w: Wallet, s: Snapshot, reply?: Approval) {
  const { client, chain, send } = local
  const { owner } = w
  const { safe, state, creation, live } = s
  if (!live) {
    await addresses(local, w.manager)
    return send(FLAT_DEPLOYER, s.data)
  }
  if (state.stage === 'owner') return send(SAFE_141.factory, encodeFunctionData({
    abi: FACTORY_ABI, functionName: 'createProxyWithNonce',
    args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
  }))
  const { at, read, root, h0, h2, guard, guardianKey, rotation } = live
  const reset = state.stage === 'enrolled'
  const ctx = context(chain, owner, root.plan, reset ? GUARDIAN : 0n, reset ? guard : root.stamp)
  const authority = root.key.profile === F ? undefined : state.stage === 'reset' ? w.successor : w.rotated
  async function sign(op: 0 | 1 | 2 | 5, body: Hex, expected: Hex, key?: Pair) {
    const intent = { ctx, op, body: hexToBytes(body) }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    if (toHex(digest) !== expected) throw new Error('Unexpected operation digest.')
    if (!key) {
      if (!w.seed || op > 1 || root.key.profile !== F) throw new Error('Missing signing key.')
      await member.call('openFlatManager', {
        seed: hexToBytes(w.seed), derivation: EVM, expected: hexToBytes(w.manager),
      })
    }
    const kind = op === 0 ? 'flat-configure' : op === 1 ? 'flat-grant' : op === 2 ? 'flat-possession' : 'flat-accept'
    return toHex(await recordStatelessThen(db, core, { kind: 'flat', signer: key ? 'device' : 'member', publicKey: key?.publicKey ?? w.manager },
      digest, { kind, chain, detail: owner }, records => key
        ? core.call<Uint8Array>('flatOriginalOperation', { ...originalKey(key), ...intent, records })
        : member.call<Uint8Array>(op === 0 ? 'flatSignConfigure' : 'flatSignGrant', { ...intent, records })))
  }
  // The guardian's deadline, if the next block can still meet it.
  async function given() {
    if (!reply || reply.chain !== chain) throw new Error('Stale or foreign guardian approval.')
    const deadline = parseDeadline(reply.deadline)
    if (deadline <= await blockTime(client)) throw new Error('The guardian approval has expired. Request a new one.')
    return deadline
  }
  async function approval(expected: Hex) {
    if (!reply || reply.chain !== chain || reply.digest !== expected || !w.guardian ||
        !await core.call<boolean>('flatOriginalVerify', {
          publicKey: hexToBytes(w.guardian), digest: hexToBytes(expected), proof: hexToBytes(reply.proof),
        })) throw new Error('Stale or foreign guardian approval.')
    return reply.proof
  }
  if (state.stage === 'ready' || state.stage === 'changed') {
    const enable = state.stage === 'ready'
    const p = enable ? manifest.profiles.leanSphincsOriginal : manifest.profiles.leanSphincsF
    const id = p.id as Hex
    const profile = {
      adapter: getAddress(p.adapter), runtime: p.runtime as Hex, dependency: getAddress(p.dependency),
      dependencyRuntime: p.dependencyRuntime as Hex, parameters: p.parameters as Hex, oneTime: p.oneTime,
    }
    if (enable) {
      await checkedCode(local, profile.adapter, profile.runtime)
      await checkedCode(local, profile.dependency, profile.dependencyRuntime)
    }
    const deadline = await flatDeadline(client)
    const proof = await sign(0, encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [id, enable, deadline]),
      await client.readContract({ ...read, functionName: 'configureDigest', args: [0n, id, enable, deadline] }), authority)
    return send(owner, encodeFunctionData({ abi, functionName: 'configure', args: [0n, profile, enable, { deadline, proof }, 0n] }))
  }
  if (reset) {
    const next = { era: RECOVERY_ERA, row: 0n, profile: ORIGINAL, material: w.successor!.publicKey }
    const digest = (accept: boolean, deadline: bigint) =>
      client.readContract({ ...read, functionName: 'resetDigest', args: [GUARDIAN, next, accept, deadline] })
    // The release keeps the guardian's deadline. The successor consents now.
    const released = await given()
    const release = await approval(await digest(false, released))
    const deadline = await flatDeadline(client)
    const body = encodeAbiParameters(parseAbiParameters('bytes32,uint64,uint64,uint64,uint128,bytes32,bytes32,uint64'),
      [h2.digest, h2.epoch, h2.writes, next.era, next.row, next.profile, next.material, deadline])
    const accept = await sign(5, body, await digest(true, deadline), w.successor)
    return send(owner, encodeFunctionData({ abi, functionName: 'reset', args: [
      GUARDIAN, next, { deadline: released, proof: release }, { deadline, proof: accept },
    ] }))
  }
  const rotate = state.stage === 'enabled'
  const enroll = state.stage === 'rotated'
  const target = rotate ? 0n : enroll ? GUARDIAN : DEVICE
  const head = rotate ? h0 : EMPTY_HEAD
  const key = rotate ? w.rotated : state.stage === 'reset' ? w.fresh! : w.device
  const next = rotate ? rotation.key : enroll ? guardianKey : credential(key.publicKey, 8, safe)
  // The grant names the same deadline as the possession proof, the guardian's when it enrolls.
  const deadline = enroll ? await given() : await flatDeadline(client)
  const body = encodeAbiParameters(parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
    [target, head.digest, head.epoch, head.writes, next.profile, next.material, next.scope, next.start, next.height, next.rights, deadline])
  const digest = (possess: boolean) => client.readContract({ ...at, functionName: 'editDigest', args: [0n, target, next, possess, deadline] })
  const possession = enroll ? await approval(await digest(true)) : await sign(2, body, await digest(true), key)
  const grant = await sign(1, body, await digest(false), authority)
  return send(owner, encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, target, next, { deadline, proof: grant }, possession, 0n] }))
}

function approvals(input: string): Approval[] {
  if (input.length > 24000) throw new Error('Response too long.')
  const list = JSON.parse(input)
  if (!Array.isArray(list) || !list.length || list.length > 2 ||
      list.some(r => !r || !chains.includes(r.chain) || typeof r.deadline !== 'string' || !/^[1-9][0-9]{0,19}$/.test(r.deadline) ||
        !/^0x[0-9a-f]{64}$/.test(r.digest) || !/^0x[0-9a-f]{11368}$/.test(r.proof)) ||
      new Set(list.map(r => r.chain)).size !== list.length) throw new Error('Invalid guardian response.')
  return list
}

export function reconcile(env: Env, member: Core, urls: readonly [string, string], action: Action,
  input = '', step = (_label: string) => {}) {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async (): Promise<Report> => {
    const w = await load(env, member, action, urls, input)
    const save = () => writeStrict(env.db, 'settings', [{ key: SETTING, value: w }])
    const both = (goal: Goal) => w.goal === goal && chains.every(chain => w.seen[chain]?.stage === goal)
    if (action === 'rotate') {
      if (!both('ready')) throw new Error('Finish setup first.')
      w.goal = 'rotated'
    }
    if (action === 'enroll') {
      const key = input.trim().toLowerCase() as Hex
      if (!both('rotated') || !/^0x[0-9a-f]{64}$/.test(key) ||
          [zeroHash, w.manager, w.rotated.publicKey, w.device.publicKey].includes(key))
        throw new Error('Finish rotation and supply a distinct guardian public key.')
      w.guardian = key
      w.goal = 'enrolled'
    }
    const publicOnly = !w.device.seed
    if (action === 'recover') {
      if (!both('enrolled') && !(publicOnly && w.goal === 'enrolled')) throw new Error('Finish guardian enrollment first.')
      w.successor = await pair(env.core)
      w.fresh = await pair(env.core)
      w.goal = 'recovered'
    }
    const replies = action === 'apply' ? approvals(input) : []
    if (replies.some(r => w.seen[r.chain]?.stage !== (w.goal === 'enrolled' ? 'rotated' : 'enrolled')) ||
        (replies.length && !w.guardian)) throw new Error('Stale guardian response. Request only missing changes.')
    await save()
    const requests = []
    const views: View[] = []
    for (const [i, chain] of chains.entries()) {
      const view: View = { chain, remaining: [] }
      views.push(view)
      step('Checking chain ' + chain)
      try {
        const local = await connectFlat(urls[i])
        if (local.chain !== chain || local.relayer) throw new Error('Expected the direct local chain ' + chain + '.')
        let previous: Stage | undefined
        for (;;) {
          const s = await inspect(local, w)
          const { stage, block } = s.state
          if (publicOnly && earlier(stage, 'enrolled')) throw new Error('The enrolled recovery authority is missing.')
          const last = w.seen[chain]
          if ((last && (earlier(stage, last.stage) || BigInt(block) < BigInt(last.block))) || earlier(w.goal, stage))
            throw new Error('Chain state moved backwards or beyond the saved intent.')
          if (previous && !earlier(previous, stage)) throw new Error('The expected change is missing.')
          w.safe = s.safe
          w.seen[chain] = s.state
          await save()
          const challenge = await request(local, w, chain, s)
          const reply = replies.find(r => r.chain === chain)
          if (challenge && !reply) requests.push(challenge)
          if (action === 'simulate') {
            await simulate(env, local, w, s)
            view.simulated = true
            break
          }
          if (stage === w.goal || action === 'check' || (challenge && !reply)) break
          step(chain + ' · ' + changes[stages.indexOf(stage)])
          previous = stage
          await advance(env, member, local, w, s, reply)
        }
      } catch (e) {
        const message = (e as Error).message
        view.error = (message || 'Unavailable').split('\n')[0].slice(0, 180)
      }
      view.state = w.seen[chain]
      view.remaining = changes.slice(stages.indexOf(view.state?.stage ?? (publicOnly ? 'enrolled' : 'empty')), stages.indexOf(w.goal))
    }
    const complete = both(w.goal) && !views.some(v => v.error)
    if (complete && w.goal === 'rotated' && w.seed) {
      delete w.seed
      await save()
    }
    return {
      owner: w.owner, safe: w.safe, goal: w.goal, guardian: w.guardian, successor: w.successor?.publicKey,
      publicOnly, views, complete, request: requests.length ? JSON.stringify(requests) : undefined,
      resetChains: requests.filter(r => r.kind === 'release').map(r => r.chain),
    }
  })
}
