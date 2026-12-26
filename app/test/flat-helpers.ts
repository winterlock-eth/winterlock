import { existsSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress, toHex } from 'viem'
import * as wasm from '../src/wasm/core.js'
import { deviceOps } from '../src/core/ops'
import { openDb } from '../src/lib/db'
import type { Core } from '../src/lib/keylog'
import { createVault } from '../src/lib/vault'

wasm.initSync({ module: readFileSync(new URL('../src/wasm/core_bg.wasm', import.meta.url)) })

export { wasm }

/** The device worker's operations, called directly. */
export function directCore(): Core {
  const ops = deviceOps(wasm)
  return { call: async (op, args, progress) => ops[op](args, progress ?? (() => {})) as any }
}

/** The payment key types that the relayer checkout RELAYER_DIR sets up: leanSPHINCS-f, and
 * leanSPHINCS:160-v1 once its POST /flat/setup takes `keyType`. A suite of wallets set up through
 * the relayer runs once for each. */
export function relayerKeyTypes(dir = process.env.RELAYER_DIR): ('leanSphincsF' | 'leanSphincs160')[] {
  const setup = dir && join(dir, 'src/flat-setup.ts')
  return setup && existsSync(setup) && readFileSync(setup, 'utf8').includes('keyType') ? ['leanSphincsF', 'leanSphincs160'] : ['leanSphincsF']
}

export const rand = (n: number) => crypto.getRandomValues(new Uint8Array(n))
export const randAddress = (): Address => getAddress(toHex(rand(20)))

/** The password of the helpers' browsers. */
export const TEST_PASSWORD = 'a test password'

/** A fresh browser's storage, its password set and unlocked: its keys are sealed as the app's are
 * (lib/vault.ts). One PBKDF2 round instead of the app's 600,000, to keep the tests quick. */
export async function freshDb(factory = new IDBFactory()) {
  const db = await openDb(factory)
  await createVault(db, TEST_PASSWORD, 1)
  return { factory, db }
}
