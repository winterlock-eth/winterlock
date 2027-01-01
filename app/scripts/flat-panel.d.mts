import type { BrowserContext, Page } from '@playwright/test'
import type { Raw } from '../e2e/ext'

export function buildLocalExtension(out: string, options: { wallet: boolean; rpc: string; relayer?: string; env?: Record<string, string> }): void
export function openSidePanel(profile: string, out: string): Promise<{ browser: BrowserContext; page: Page; panel: Raw; ws: string }>
export const el: (id: string) => string
