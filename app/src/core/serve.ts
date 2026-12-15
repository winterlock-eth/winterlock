// A Web Worker of the core: the WebAssembly bindings and the operations of ops.ts, off the page's
// thread. Each entry point supplies only its own operation table.

import init, * as wasm from '../wasm/core.js'
import type { Op } from './ops'

export function serve(table: (w: typeof wasm) => Record<string, Op>) {
  const ready = init()
  let ops: Record<string, Op> | undefined
  self.onmessage = async (e: MessageEvent) => {
    const { id, op, args } = e.data
    try {
      await ready
      ops ??= table(wasm)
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
