// The intro before the password (src/screens/intro.tsx): which routes show it, where its Back and
// Next go, where the password's Back goes after it, and the step bar the password keeps. The routes
// are the welcome's (src/screens/onboarding.tsx): create, wallet and safe under /setup/start/.

import { describe, expect, it } from 'vitest'
import { TEXTS, introAt, introWays, passwordBack, passwordFirst } from '../src/screens/intro'
import { passwordSteps } from '../src/screens/setup'

const start = (intent: string) => `/setup/start/${intent}`

describe('the intro before the password', () => {
  it('"I have a wallet" and "I have a Safe" open on the intro, not on the password', () => {
    expect(introAt(start('wallet'))).toBe('wallet')
    expect(introAt(start('safe'))).toBe('safe')
    expect(passwordFirst(start('wallet'))).toBe(false)
    expect(passwordFirst(start('safe'))).toBe(false)
  })

  it('"Create a new wallet" goes straight to the password, as do More options and the rest of the setup', () => {
    for (const path of [start('create'), '/setup/device/phone', '/setup/device/companion', '/setup', '/setup/key', start('wallet') + '/next', start('safe') + '/next']) {
      expect(introAt(path)).toBeNull()
      expect(passwordFirst(path)).toBe(true)
    }
    for (const path of ['/', '/settings', '/install']) {
      expect(introAt(path)).toBeNull()
      expect(passwordFirst(path)).toBe(false)
    }
  })

  it('Back goes to the welcome, Next on to the password, and the password’s Back to the intro', () => {
    for (const kind of ['wallet', 'safe'] as const) {
      const { back, next } = introWays(kind)
      expect(back).toBe('/')
      expect(next).toBe(`${start(kind)}/next`)
      expect(introAt(next)).toBeNull()
      expect(passwordFirst(next)).toBe(true)
      expect(passwordBack(next)).toBe(start(kind))
      expect(introAt(passwordBack(next))).toBe(kind)
    }
    for (const path of [start('create'), '/setup/device/browser', '/setup', undefined]) expect(passwordBack(path)).toBe('/')
  })

  it('the intro is no step: the password stays step 1 of the setup, which ends as the choice does', () => {
    const wallet = passwordSteps(introWays('wallet').next)
    const safe = passwordSteps(introWays('safe').next)
    expect(wallet).toEqual(passwordSteps(start('wallet')))
    expect(safe).toEqual(passwordSteps(start('safe')))
    expect(wallet.at).toBe(0)
    expect(wallet.steps[0]).toBe('Choose a password')
    expect(wallet.steps.at(-1)).toBe('Move your funds in')
    expect(safe.steps.at(-1)).toBe('Join your Safe')
    expect(passwordSteps(start('create')).steps).toHaveLength(wallet.steps.length)
  })

  it('its words claim nothing stronger than hash-based keys', () => {
    const words = JSON.stringify(TEXTS)
    expect(words).toContain('hash-based keys')
    expect(words).not.toMatch(/quantum-proof|audited|swap|protect/i)
  })
})
