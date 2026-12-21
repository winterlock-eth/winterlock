import { expect, test } from 'vitest'
import { trackInput } from '../src/lib/input-mode'

test('keys that move focus turn the focus looks on, a press turns them off', () => {
  const on: Record<string, (e: unknown) => void> = {}
  const dataset: Record<string, string> = {}
  trackInput({ addEventListener: (t: string, f: any) => { on[t] = f }, documentElement: { dataset } } as any)
  on.keydown({ key: 'Enter' })
  expect(dataset.input).toBeUndefined()
  on.keydown({ key: 'Tab' })
  expect(dataset.input).toBe('keys')
  on.pointerdown({})
  expect(dataset.input).toBe('pointer')
  on.keydown({ key: 'ArrowDown' })
  expect(dataset.input).toBe('keys')
})
