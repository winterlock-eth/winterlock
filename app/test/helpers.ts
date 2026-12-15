export { TEST_PASSWORD, directCore, freshDb, rand, randAddress, wasm } from './flat-helpers'
export type { Hex } from '../src/lib/db'

export function hexBytes(h: string): Uint8Array {
  return Uint8Array.from(Buffer.from(h.slice(2), 'hex'))
}
