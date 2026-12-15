// The page's side of the core's workers: calls with progress and short-lived key sessions.

import type { Progress } from './ops'

type Pending = { resolve: (v: any) => void; reject: (e: Error) => void; progress?: Progress }

export class CoreError extends Error {}

export class WorkerClient {
  private worker: Worker
  private next = 1
  private pending = new Map<number, Pending>()

  constructor(worker: Worker) {
    this.worker = worker
    this.worker.onmessage = (e: MessageEvent) => {
      const { id, ok, value, error, progress } = e.data
      const p = this.pending.get(id)
      if (!p) return
      if (progress) {
        p.progress?.(progress.done, progress.total)
        return
      }
      this.pending.delete(id)
      if (ok) p.resolve(value)
      else p.reject(new CoreError(error))
    }
    this.worker.onerror = (e) => {
      for (const p of this.pending.values()) p.reject(new CoreError(e.message || 'the worker failed'))
      this.pending.clear()
    }
  }

  call<T>(op: string, args: unknown = {}, progress?: Progress): Promise<T> {
    const id = this.next++
    return new Promise<T>((resolve, reject) => {
      this.pending.set(id, { resolve, reject, progress })
      this.worker.postMessage({ id, op, args })
    })
  }

  terminate() {
    this.worker.terminate()
    for (const p of this.pending.values()) p.reject(new CoreError('stopped'))
    this.pending.clear()
  }
}

let device: WorkerClient | undefined

/** The long-lived device worker. */
export function core(): WorkerClient {
  device ??= new WorkerClient(new Worker(new URL('./device-worker.ts', import.meta.url), { type: 'module' }))
  return device
}

// Keep each signing key in a dedicated worker and discard all of its WASM memory on end().
export function keySession(worker: Worker) {
  const w = new WorkerClient(worker)
  return {
    call: <T>(op: string, args?: unknown, progress?: Progress) => w.call<T>(op, args, progress),
    end() {
      // it zeroes what it holds, then it stops; stopping discards its memory either way
      w.call('forget').catch(() => {}).finally(() => w.terminate())
      setTimeout(() => w.terminate(), 500)
    },
  }
}

export const memberSession = () => keySession(new Worker(new URL('./member-worker.ts', import.meta.url), { type: 'module' }))

export type MemberSession = ReturnType<typeof memberSession>
