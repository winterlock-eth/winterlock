// The signer phone's codes: requests cut into animated QR codes, replies put back together and the
// QR reader, in the test tool's WebAssembly (android/testtool, admin_bg.wasm), which only a screen
// that asks a phone loads.
import type * as AdminWasm from '../wasm/admin.js'

let loading: Promise<typeof AdminWasm> | undefined

/** The test tool's WebAssembly, loaded once. */
export function adminWasm(): Promise<typeof AdminWasm> {
  loading ??= import('../wasm/admin.js').then(async (m) => {
    await m.default()
    return m
  })
  return loading
}
