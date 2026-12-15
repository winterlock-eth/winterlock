// Read-only diagnostics over the board's framed serial protocol. No wallet
// operation is available over this link.
import { Deframer, type Frame, Reader, T, encode } from './frame'
import type { Transport } from './transport'

export class BoardError extends Error {
  constructor(readonly code: number | 'timeout' | 'disconnected' | 'restarted', message: string) {
    super(message)
  }
}

export interface BoardStatus {
  protocol: 0
  version: string
  storage: 'blank' | 'occupied' | 'failed'
  testHooks: boolean
}

export function parseStatus(bytes: Uint8Array): BoardStatus {
  const r = new Reader(bytes)
  if (r.u8() !== 0) throw new Error('Unsupported board status protocol')
  const version = r.text()
  const storage = (['blank', 'occupied', 'failed'] as const)[r.u8()]
  if (!storage) throw new Error('Unknown board storage state')
  r.end()
  return { protocol: 0, version, storage, testHooks: version.includes('WINTERLOCK-TEST-HOOKS') }
}

function parseError(bytes: Uint8Array) {
  const r = new Reader(bytes)
  const error = { code: r.u8(), text: r.text() }
  r.end()
  return error
}

interface Pending {
  type: number
  answer: number
  resolve(f: Frame): void
  reject(e: Error): void
}

type Listener<A> = (a: A) => void

export class BoardClient {
  private d = new Deframer()
  private pending = new Map<number, Pending>()
  private nextId = 1
  private quiet: ReturnType<typeof setTimeout> | undefined
  private open = false
  private booted = new Set<Listener<BoardStatus>>()
  private closedL = new Set<Listener<string>>()
  /** Frames that answered no request of this client (another client's, or late ones). */
  strays = 0

  constructor(readonly transport: Transport) {}

  async connect() {
    await this.transport.open({ data: (b) => this.data(b), closed: (why) => this.closed(why) })
    this.open = true
  }

  get connected() {
    return this.open
  }

  /** A request of this client is waiting for its answer. */
  get busy() {
    return this.pending.size > 0
  }

  /** The bootloader's text and anything else that wasn't a frame, for diagnostics. */
  get noise() {
    return this.d.noise
  }

  onBooted(f: Listener<BoardStatus>) {
    this.booted.add(f)
    return () => this.booted.delete(f)
  }

  onClosed(f: Listener<string>) {
    this.closedL.add(f)
    return () => this.closedL.delete(f)
  }

  async close() {
    if (!this.open) return
    await this.transport.close()
    this.closed('closed by the app')
  }

  private closed(why: string) {
    if (!this.open) return
    this.open = false
    clearTimeout(this.quiet)
    for (const p of this.pending.values()) p.reject(new BoardError('disconnected', why))
    this.pending.clear()
    for (const f of this.closedL) f(why)
  }

  private data(b: Uint8Array) {
    this.d.push(b)
    this.drain()
  }

  private drain() {
    let f: Frame | null
    while ((f = this.d.next())) this.frame(f)
    clearTimeout(this.quiet)
    // a frame that started and stopped for 500 ms is given up (the Python client's pause)
    if (this.d.held())
      this.quiet = setTimeout(() => {
        const before = this.d.held()
        this.d.stalled()
        if (this.d.held() !== before) this.drain()
      }, 500)
  }

  private frame(f: Frame) {
    if (f.type === T.EV_BOOTED && f.id === 0) {
      // the board started again: whatever it was doing is gone
      for (const p of this.pending.values()) p.reject(new BoardError('restarted', 'the board restarted'))
      this.pending.clear()
      let s: BoardStatus
      try {
        s = parseStatus(f.payload)
      } catch {
        return
      }
      for (const l of this.booted) l(s)
      return
    }
    const p = this.pending.get(f.id)
    if (!p) {
      this.strays++
      return
    }
    this.pending.delete(f.id)
    if (f.type === T.A_ERROR) {
      let e = { code: 0, text: 'an error the app can’t read' }
      try {
        e = parseError(f.payload)
      } catch {
        /* keep the generic one */
      }
      p.reject(new BoardError(e.code, e.text))
    } else if (f.type !== p.answer) {
      p.reject(new Error(`the board answered request type ${p.type} with type ${f.type}`))
    } else p.resolve(f)
  }

  private id(): number {
    const id = this.nextId
    this.nextId = (this.nextId % 0xffff) + 1
    return id
  }

  private async request(type: typeof T.STATUS | typeof T.CANCEL, answer: number, timeoutMs: number): Promise<Frame> {
    if (!this.open) throw new BoardError('disconnected', 'no board connected')
    const id = this.id()
    let timer: ReturnType<typeof setTimeout> | undefined
    const response = new Promise<Frame>((resolve, reject) => {
      this.pending.set(id, { type, answer, resolve, reject })
      timer = setTimeout(() => reject(new BoardError('timeout', 'No board response')), timeoutMs)
    })
    try {
      const [, frame] = await Promise.all([this.transport.write(encode(type, id)), response])
      return frame
    } finally {
      clearTimeout(timer)
      this.pending.delete(id)
    }
  }

  /**
   * A short request: a timeout, and retries (each with a new id), after a timeout or after the
   * board restarted while it waited. Many ESP32 boards reset when their port opens, so the first
   * STATUS can meet BOOTED. Every short request only reads, or cancels, so asking again is safe.
   */
  private async short(type: typeof T.STATUS | typeof T.CANCEL, answer: number, timeoutMs = 4000, tries = 3): Promise<Frame> {
    let last: unknown
    for (let i = 0; i < tries; i++) {
      try {
        return await this.request(type, answer, timeoutMs)
      } catch (e) {
        last = e
        if (!(e instanceof BoardError && (e.code === 'timeout' || e.code === 'restarted'))) throw e
      }
    }
    throw last
  }

  async status(): Promise<BoardStatus> {
    return parseStatus((await this.short(T.STATUS, T.A_STATUS)).payload)
  }

  async cancel(): Promise<void> {
    const reply = await this.short(T.CANCEL, T.A_DONE, 3000, 2)
    if (reply.payload.length) throw new Error('Unexpected CANCEL response')
  }
}
