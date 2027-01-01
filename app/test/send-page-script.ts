// The site's sending page (send/send.js), a classic script, as a test reads it: run without a
// document it hands out its pure part.

import { readFileSync } from 'node:fs'
import { runInNewContext } from 'node:vm'
import type { Hex } from 'viem'

export interface PageCall { chain: number; to: string; data: string }
export interface Described { kind: string; target: string; targets: { address: string; is: string }[]; lines: { text: string; warn?: boolean }[]; fee: { text: string } | null; deadline: number | null }
export interface SendPage {
  parseInput(text: string): PageCall
  describe(call: PageCall): Described
  checkTarget(target: { address: string; is: string }, code: unknown, slot0?: unknown): string
  SELECTORS: Record<string, string>
  /** each proxy's runtime code, and its release */
  SAFE_PROXIES: Record<Hex, string>
  SAFE_SINGLETONS: Record<string, string>
  SIGNER_PREFIX: string
  BATCHER: string
}

const fixture = { exports: {} as SendPage }
runInNewContext(readFileSync(new URL('../../send/send.js', import.meta.url), 'utf8'), { module: fixture }, { filename: 'send.js' })
/** The page's pure part. What it returns was made in another context: compare it with `plain`. */
export const sendPage = fixture.exports
export const plain = <T>(value: T): T => JSON.parse(JSON.stringify(value))
