import type { Raw } from '../e2e/ext'

interface Scanned { bytes: string; codes: string[] }

export function buildPhone(shipped?: boolean): string
export function phoneCore(dir: string, panel: () => Raw, core?: string): Promise<{
  scan(): Promise<Scanned>
  sign(request: Scanned): string[]
  read(reply: string[]): Promise<void>
  closed(): Promise<void>
  pair(): Promise<void>
  warnings(): string
  safe(): string
  answer(request: Uint8Array): Uint8Array
  approve(): Promise<string>
}>
