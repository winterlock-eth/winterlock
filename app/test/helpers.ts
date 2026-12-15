export { TEST_PASSWORD, directCore, freshDb, rand, randAddress, wasm } from './flat-helpers'
export type { Hex } from '../src/lib/db'

/** What extension/background.js keeps for the toolbar icon's count (#172), by key: its own
 * IndexedDB database, in the global `indexedDB`. */
export async function backgroundKept(): Promise<Record<string, any>> {
  const d = await new Promise<IDBDatabase>((ok, no) => {
    const r = indexedDB.open('winterlock-waiting', 1)
    r.onupgradeneeded = () => r.result.createObjectStore('kept')
    r.onsuccess = () => ok(r.result)
    r.onerror = () => no(r.error)
  })
  return new Promise((ok, no) => {
    const s = d.transaction('kept').objectStore('kept')
    const k = s.getAllKeys()
    const v = s.getAll()
    v.onsuccess = () => {
      d.close()
      ok(Object.fromEntries(k.result.map((key, i) => [String(key), v.result[i]])))
    }
    v.onerror = () => no(v.error)
  })
}

export function hexBytes(h: string): Uint8Array {
  return Uint8Array.from(Buffer.from(h.slice(2), 'hex'))
}
