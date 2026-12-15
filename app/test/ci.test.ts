// Keep the live suites out of automated browser runs. Require every selected file, even when
// the private relayer or an optional piece disappeared on an otherwise green worker.
import { describe, expect, it } from 'vitest'
import local from '../playwright.config'
import packages from '../playwright.extension.config'
import { preflight, results, specs, summary } from '../e2e/ci'
import { compareRuns } from '../e2e/compare-runs'

const ignore = [local.projects!.find((p) => p.name === 'local')!.testIgnore!].flat() as RegExp[]
const files = (tier: Parameters<typeof specs>[0]) => specs(tier, ignore, packages.testMatch as RegExp)

describe('browser regression coverage', () => {
  it('keeps the public run explicit, and the offline web and installed-extension suites disjoint', () => {
    const partial = files('public')
    const smoke = files('smoke')
    const full = files('full')
    const extension = files('extension')
    expect(partial).toEqual(['e2e/flat-local.spec.ts', 'e2e/flat-lock.spec.ts', 'e2e/flat-release.spec.ts'])
    expect(partial).not.toContain('e2e/admin-queues.spec.ts')
    expect(smoke).toEqual(expect.arrayContaining(['e2e/admin-queues.spec.ts', 'e2e/companion.spec.ts']))
    expect(full).toEqual(expect.arrayContaining([...smoke, 'e2e/admin-ops.spec.ts', 'e2e/admin-move.spec.ts']))
    expect(extension).toEqual(expect.arrayContaining(['e2e/extension.spec.ts', 'e2e/extension-dapp.spec.ts', 'e2e/extension-firefox.spec.ts', 'e2e/extension-again.spec.ts', 'e2e/extension-companion.spec.ts', 'e2e/extension-lock.spec.ts', 'e2e/extension-welcome.spec.ts', 'e2e/extension-recovery.spec.ts']))
    expect(files('store')).toEqual(extension.filter(f => !['e2e/extension.spec.ts', 'e2e/extension-companion.spec.ts'].includes(f)))
    expect(extension.filter((file) => full.includes(file))).toEqual([])
    expect([...full, ...extension].filter((file) => /-live|walletconnect|store-shots/.test(file))).toEqual([])
    expect(summary('public', partial, new Map()).markdown).toContain('Partial check')
  })

  it('requires all ten passes in each of the three isolated repeat cases', () => {
    const selected = files('repeat')
    expect(selected).toEqual(['e2e/admin-batch.spec.ts', 'e2e/admin-checked-queue.spec.ts', 'e2e/admin-ops.spec.ts'])
    const report = new Map(selected.map(file => [file.slice(4), { passed: 10, failed: 0, skipped: 0, flaky: 0, reasons: new Set<string>() }]))
    expect(summary('repeat', selected, report).incomplete).toEqual([])
    report.get('admin-ops.spec.ts')!.passed--
    expect(summary('repeat', selected, report).incomplete).toEqual(['admin-ops'])
  })

  it.each(['smoke', 'full', 'extension', 'store', 'repeat'] as const)('requires the private relayer for %s', (tier) => {
    expect(() => preflight(tier, {})).toThrow('RELAYER_BUILD')
  })

  it('requires an actual pass even if the spec declares that failure is expected', () => {
    const report = results({
      suites: [{
        file: 'setup.spec.ts',
        specs: [{ tests: [
          { projectName: 'local', status: 'expected', expectedStatus: 'passed' },
          { projectName: 'local', status: 'expected', expectedStatus: 'failed' },
        ] }],
      }],
    })
    expect(summary('full', ['e2e/setup.spec.ts'], report).incomplete).toEqual(['setup'])
  })

  it('fails on missing files, flaky cases and skips within a passing file', () => {
    const report = results({
      suites: [
        {
          file: 'setup.spec.ts',
          suites: [
            {
              file: 'setup.spec.ts',
              specs: [
                { tests: [{ projectName: 'local', status: 'expected', expectedStatus: 'passed' }] },
                { tests: [{ projectName: 'local', status: 'skipped', expectedStatus: 'skipped', annotations: [{ type: 'skip', description: 'missing capability' }] }] },
              ],
            },
          ],
        },
        { file: 'lock.spec.ts', specs: [{ tests: [{ projectName: 'local', status: 'flaky', expectedStatus: 'passed' }] }] },
        { file: 'send.spec.ts', specs: [{ tests: [{ projectName: 'local', status: 'expected', expectedStatus: 'passed' }] }] },
      ],
    })
    const check = summary('full', ['e2e/setup.spec.ts', 'e2e/lock.spec.ts', 'e2e/send.spec.ts', 'e2e/absent.spec.ts'], report)
    expect(check.incomplete).toEqual(['setup', 'lock', 'absent'])
    expect(check.markdown).toContain('missing capability')
    expect(summary('full', ['e2e/send.spec.ts'], report).incomplete).toEqual([])
  })
})

describe('comparing browser runs', () => {
  const report = (...titles: string[]) => ({
    suites: [{
      file: 'setup.spec.ts',
      suites: [{
        file: 'setup.spec.ts',
        specs: titles.map(title => ({ title, tests: [{ projectName: 'local', status: 'expected', expectedStatus: 'passed' }] })),
      }],
    }],
  })

  it('flags a removed story even when the file and total count stay the same', () => {
    expect(compareRuns(report('create', 'send', 'send'), report('send', 'create', 'receive'))).toEqual({
      missing: ['local / setup.spec.ts / send'],
      added: ['local / setup.spec.ts / receive'],
      problems: [],
    })
  })

  it('requires a clean baseline and flags expected failures as well as skips and flakes', () => {
    const bad = report('restore', 'send', 'lock')
    const specs = bad.suites[0].suites[0].specs
    specs[0].tests[0].expectedStatus = 'failed'
    specs[1].tests[0].status = 'skipped'
    specs[2].tests[0].status = 'flaky'
    expect(() => compareRuns(bad, report('send'))).toThrow('clean passing baseline')
    expect(() => compareRuns(report(), bad)).toThrow('Empty')
    expect(compareRuns(report('restore', 'send', 'lock'), bad).problems).toHaveLength(3)
  })
})
