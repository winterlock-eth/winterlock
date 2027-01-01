// The wallets that exit/check.sh acts on, made on the local chain that the script started. Each
// is made by the app's own code, not by the exit tool: the extension's setup (src/lib/flat-owner.ts,
// setupFlat) with the keys of the core's WebAssembly, and the words as the core spells them. So the
// script shows that the tool finds and signs for a wallet that the extension made.
//
// Run by the app's vitest, which knows the app's modules: from app/, `vitest run --dir ../exit/check
// wallets` with EXIT_CHECK_RPC (the chain) and EXIT_CHECK_DIR (where the wallets' files go). Each
// wallet gets three files: NAME.words (test words, on a local chain only), NAME.member and NAME.safe.
import { writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { type Address, type Hex, encodeFunctionData, hexToBytes, zeroHash } from 'viem'
import { expect, it, vi } from 'vitest'
import { setupFlatLocal } from '../../../app/scripts/flat-local.mjs'
import { flatManagerOps } from '../../../app/src/core/ops'
import { FLAT_DEPLOYER } from '../../../app/src/lib/flat-address'
import { wordsKeys } from '../../../app/src/lib/flat-find'
import { LEAN160_ID } from '../../../app/src/lib/flat-lean160'
import { FACTORY_ABI, type Local, OWNER_ABI, WORDS_ROW, addresses, connectFlat, setupFlat, stored } from '../../../app/src/lib/flat-owner'
import { makeWords, readWords, sendWords, signWords, takeOldWords } from '../../../app/src/lib/flat-words'
import type { Core } from '../../../app/src/lib/keylog'
import { SAFE_141, initializer } from '../../../app/src/lib/solo'
import { directCore, freshDb, wasm } from '../../../app/test/flat-helpers'

// Safe's locally compiled release, pinned as a development build of the wallet pins it.
await vi.hoisted(async () => {
  const { walletPins } = await import('../../../app/scripts/wallet-local')
  vi.stubGlobal('__LOCAL_SAFE_PINS__', walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development'))
})

const url = process.env.EXIT_CHECK_RPC
const dir = process.env.EXIT_CHECK_DIR

async function chain(): Promise<Local> {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  vi.stubEnv('VITE_FLAT_RPC', url!)
  return connectFlat(url!)
}

/** The worker that holds the recovery words' keys, called directly. */
function managerCore(): Core {
  const session = flatManagerOps(wasm)
  return { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as never }
}

function write(name: string, words: string, member: Address, safe: Address) {
  for (const [kind, value] of [['words', words], ['member', member], ['safe', safe]])
    writeFileSync(join(dir!, `${name}.${kind}`), value + '\n', { mode: 0o600 })
}

const rowAt = (local: Local, member: Address, row: bigint) =>
  local.client.readContract({ address: member, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })
const wordsRow = (local: Local, member: Address) => rowAt(local, member, WORDS_ROW)

it.skipIf(!url || !dir)('the flat contracts and Safe 1.4.1 on the local chain', async () => {
  await setupFlatLocal(url!)
}, 120_000)

// A wallet as the extension sets it up: 12 words, their first key the member's manager, their
// payment key in the words' row for the wallet's own Safe.
it.skipIf(!url || !dir).each(['w1', 'w2', 'w3', 'w4', 'w5'])('a wallet that the extension sets up: %s', async name => {
  const local = await chain()
  const manager = managerCore()
  const { db } = await freshDb()
  const made = await setupFlat({ db, core: directCore() }, manager, local)
  const saved = await stored(db) as { managerSeed: Hex }
  const seed = hexToBytes(saved.managerSeed)
  expect(seed.length).toBe(16)
  const keys = await wordsKeys(manager, seed)
  const row = await wordsRow(local, made.owner)
  expect([row.key.profile, row.key.material, row.key.scope, row.key.rights]).toEqual([LEAN160_ID, keys.payment, made.safe, 8])
  write(name, wasm.phrase_12_of_seed(seed), made.owner, made.safe)
}, 300_000)

// A wallet of 24 words with nothing in the words' row: the member and its Safe alone, as the
// app's library derives and deploys them for the words' first key.
it.skipIf(!url || !dir)('a wallet whose words have no payment key in the member: w6', async () => {
  const local = await chain()
  const seed = crypto.getRandomValues(new Uint8Array(32))
  const keys = await wordsKeys(managerCore(), seed)
  const { owner, safe, data, creation } = await addresses(local, keys.manager)
  await local.send(FLAT_DEPLOYER, data)
  await local.send(SAFE_141.factory, encodeFunctionData({
    abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
  }))
  expect((await wordsRow(local, owner)).stamp).toBe(zeroHash)
  expect(await local.client.getCode({ address: safe })).toBeTruthy()
  write('w6', wasm.phrase_of_seed(seed), owner, safe)
}, 300_000)

// A wallet whose recovery words were changed, as the extension's Security screen changes them:
// the old 12 words typed, 24 new ones made, both signed and sent. The member keeps the address
// that the first words gave, and both of its keys of the words are the new words' afterwards.
it.skipIf(!url || !dir)('a wallet whose recovery words were changed: w7', async () => {
  const local = await chain()
  const manager = managerCore()
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const made = await setupFlat(env, manager, local)
  const first = hexToBytes((await stored(db) as { managerSeed: Hex }).managerSeed)
  const old = wasm.phrase_12_of_seed(first)
  const networks = [{ chain: local.chain, local }]
  const read = await readWords(env, networks)
  const seed = await takeOldWords(manager, read, old)
  const next = await makeWords(manager)
  await signWords(env, manager, read, { old: seed, next: next.seed }, () => {})
  await sendWords(env, networks, () => {})
  expect(next.words.length).toBe(24)
  const keys = await wordsKeys(managerCore(), next.seed)
  expect((await rowAt(local, made.owner, 0n)).key.material).toBe(keys.manager)
  expect((await wordsRow(local, made.owner)).key.material).toBe(keys.payment)
  write('w7', next.words.join(' '), made.owner, made.safe)
  writeFileSync(join(dir!, 'w7old.words'), old + '\n', { mode: 0o600 })
}, 300_000)
