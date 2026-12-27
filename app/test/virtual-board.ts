// The board's own Rust (hardware/board-signer/wasm) behind the wallet's client, on a link that
// delivers bytes in this thread, and a person's hands on its two buttons. It is built beforehand:
// scripts/build-board.sh. With BOARD_TESTS=1, as in CI, a missing board fails a test that needs it
// where it would skip it.
import { existsSync } from 'node:fs'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { BoardClient } from '../src/board/client'
import type { Transport, TransportEvents } from '../src/board/transport'

const file = fileURLToPath(new URL('../../target/board/js/winterlock_board_wasm.js', import.meta.url))
export const BOARD_BUILT = existsSync(file)
export const BOARD_REQUIRED = process.env.BOARD_TESTS === '1'

const [LEFT, RIGHT, BOTH] = [1, 2, 3]
const PIN = [2, 0, 2, 6]

export class VirtualBoard implements Transport {
  readonly kind = 'serial' as const
  readonly label = 'virtual board'
  readonly client = new BoardClient(this)
  /** Whether a frame from the board gets through. */
  passes: (frame: Uint8Array) => boolean = () => true
  private readonly made: { new (host: object, image: Uint8Array): any; partition_size(): number; sector_size(): number }
  private readonly image: Uint8Array
  private board: any
  private events: TransportEvents | undefined

  constructor() {
    if (!BOARD_BUILT) throw new Error('the virtual board is not built: run app/scripts/build-board.sh')
    this.made = createRequire(import.meta.url)(file).VirtualBoard
    this.image = new Uint8Array(this.made.partition_size()).fill(0xff)
  }

  async open(events: TransportEvents) {
    this.events = events
    this.start()
  }

  async close() {
    this.events = undefined
  }

  async write(bytes: Uint8Array) {
    this.board.receive(bytes)
  }

  /** Starts it from what it stored, as the reset button does. */
  start() {
    if (this.board) {
      const size = this.made.sector_size()
      for (const i of this.board.take_dirty()) this.image.set(this.board.sector(i), i * size)
      this.board.free()
    }
    const send = (bytes: Uint8Array) => { if (this.passes(bytes)) this.events?.data(bytes.slice()) }
    this.board = new this.made({ send, show() {} }, this.image)
  }

  /** The title, then what the screen says. */
  get screen(): string[] {
    return this.board.text().split('\n').map((line: string) => line.trim())
  }

  private until(shown: (screen: string[]) => boolean, press: () => void) {
    for (let i = 0; !shown(this.screen); i++) {
      if (i > 60) throw new Error(`the board doesn't get there: ${this.screen.join(' / ')}`)
      press()
    }
  }

  /** The PIN, whose digits each start at a random one. */
  pin() {
    for (const item of [...PIN, 'OK']) {
      this.until(screen => screen.join(' ').includes(`[${item}]`), () => this.board.button(RIGHT))
      this.board.button(BOTH)
    }
  }

  /** Leaves what the board shows after a request, for its home screen. */
  leave() {
    this.until(screen => screen[0].startsWith('Winterlock'), () => this.board.button(this.screen.at(-1)!.includes('hold both: ok') ? BOTH : RIGHT))
  }

  /** Goes through a setup that the client asked for. */
  choosePin() {
    this.board.button(RIGHT)
    this.board.button(RIGHT)
    this.pin()
    this.pin()
  }

  /** Reads a request to its last page and approves it there. Returns the pages. */
  approve(): string[][] {
    const pages = [this.screen]
    this.until(screen => screen.at(-1)!.endsWith('hold both: approve'), () => {
      this.board.button(RIGHT)
      pages.push(this.screen)
    })
    this.board.button(BOTH)
    return pages
  }

  press(button: 'left' | 'right' | 'both') {
    this.board.button({ left: LEFT, right: RIGHT, both: BOTH }[button])
  }
}

/** A board with a PIN, unlocked, and its client. */
export async function boardReady() {
  const board = new VirtualBoard()
  await board.client.connect()
  const done = board.client.setup()
  await Promise.resolve()
  board.choosePin()
  await done
  board.leave()
  return board
}
