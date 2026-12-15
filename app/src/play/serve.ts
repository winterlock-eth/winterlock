// src/core/serve.ts for the play server (vite.play.config.ts puts this in its place): the same
// messages to and from the page, answered by the stand-in core (core.ts), without WebAssembly.

import { standInOps } from './core'

export function serve(kind: 'device' | 'member' | 'flat-manager') {
  const ops = kind === 'flat-manager' ? undefined : standInOps(kind)
  self.onmessage = async (e: MessageEvent) => {
    const { id, op, args } = e.data
    try {
      if (!ops) throw new Error('The play page cannot sign flat manager requests.')
      const value = await ops[op](args, (done, total) => self.postMessage({ id, progress: { done, total } }))
      self.postMessage({ id, ok: true, value })
    } catch (err) {
      self.postMessage({ id, ok: false, error: err instanceof Error ? err.message : String(err) })
    }
  }
}
