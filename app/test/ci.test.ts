// Keep the live suites out of automated browser runs. Require every selected file, even when
// the private relayer or an optional piece disappeared on an otherwise green worker.
import { describe, expect, it } from 'vitest'
import { preflight, results, specs, summary } from '../e2e/ci'
import { compareRuns } from '../e2e/compare-runs'

describe('browser regression coverage', () => {
  it('requires all public cases in trusted runs and keeps private fixtures out of PRs', () => {
    expect(specs('public')).toEqual(['e2e/flat-local.spec.ts', 'e2e/flat-lock.spec.ts', 'e2e/flat-release.spec.ts', 'e2e/flat-signer.spec.ts'])
    expect(specs('smoke')).toEqual([...specs('public'), 'e2e/flat-packages.spec.ts', 'e2e/flat-feedback.spec.ts', 'e2e/flat-relay.spec.ts'])
    expect(specs('full')).toEqual(specs('smoke'))
    expect(specs('store')).toEqual(['e2e/flat-packages.spec.ts'])
    expect(specs('extension')).toEqual(['e2e/flat-local.spec.ts', ...specs('store'), 'e2e/flat-feedback.spec.ts'])
    expect(summary('public', specs('public'), new Map()).markdown).toContain('Partial check')
  })

  it('requires ten clean runs of all four local scripts for the repeat gate', () => {
    const selected = specs('repeat')
    expect(selected).toEqual(['e2e/flat-local.spec.ts'])
    const report = new Map([['flat-local.spec.ts', { passed: 40, failed: 0, skipped: 0, flaky: 0, reasons: new Set<string>() }]])
    expect(summary('repeat', selected, report).incomplete).toEqual([])
    report.get('flat-local.spec.ts')!.passed--
    expect(summary('repeat', selected, report).incomplete).toEqual(['flat-local'])
  })

  it.each(['smoke', 'full'] as const)('requires the private relayer for %s', tier => {
    expect(() => preflight(tier, {})).toThrow('RELAYER_DIR')
  })

  it.each(['extension', 'store'] as const)('requires extension packages for %s', tier => {
    expect(() => preflight(tier, {})).toThrow('EXTENSION_DIR')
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
