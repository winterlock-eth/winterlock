// A Web Worker of the core: the WebAssembly bindings and the operations of ops.ts, off the page's
// thread. Each entry point supplies only its own operation table.

import init, * as wasm from '../wasm/core.js'
import { deviceOps, flatManagerOps, memberOps } from './ops'

const operations = { device: deviceOps, member: memberOps, 'flat-manager': flatManagerOps }

export function serve(kind: keyof typeof operations) {
  const ready = init()
  let ops: ReturnType<typeof deviceOps> | undefined
  self.onmessage = async (e: MessageEvent) => {
    const { id, op, args } = e.data
    try {
      await ready
      ops ??= operations[kind](wasm)
      if (!Object.hasOwn(ops, op)) throw new Error(`unknown operation ${op}`)
      const f = ops[op]
      let last = 0
      const value = await f(args, (done, total) => {
        const now = performance.now()
        if (now - last > 50 || done === total) {
          last = now
          self.postMessage({ id, progress: { done, total } })
        }
      })
      self.postMessage({ id, ok: true, value })
    } catch (err) {
      self.postMessage({ id, ok: false, error: err instanceof Error ? err.message : String(err) })
    }
  }
}
