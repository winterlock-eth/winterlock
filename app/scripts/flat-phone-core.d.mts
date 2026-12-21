import type { Raw } from '../e2e/ext'

interface Scanned { bytes: string; codes: string[] }

export function phoneCore(dir: string, panel: () => Raw): Promise<{
  scan(): Promise<Scanned>
  sign(request: Scanned): string[]
  read(reply: string[]): Promise<void>
  closed(): Promise<void>
  pair(): Promise<void>
  warnings(): string
  approve(): Promise<string>
}>
