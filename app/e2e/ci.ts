// Public tests require only the public checkout. Trusted runs additionally
// exercise actual extension packages and a reviewed private relayer fixture.
import { spawnSync } from 'node:child_process'
import { appendFileSync, existsSync, readFileSync, realpathSync, rmSync, statSync } from 'node:fs'
import { homedir } from 'node:os'
import { basename, dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const app = join(here, '..')

const PUBLIC = ['flat-local', 'flat-lock', 'flat-release', 'flat-signer']
const PACKAGES = ['flat-packages']
const TRUSTED = [...PUBLIC, ...PACKAGES, 'flat-feedback', 'flat-relay']
const REPETITIONS = 10
const tiers = {
  public: PUBLIC,
  smoke: TRUSTED,
  full: TRUSTED,
  extension: ['flat-local', ...PACKAGES, 'flat-feedback'],
  store: PACKAGES,
  repeat: ['flat-local'],
}
type Tier = keyof typeof tiers

export function specs(tier: Tier): string[] {
  return tiers[tier].map(name => {
    const file = name + '.spec.ts'
    requireFile(join(here, file), 'e2e/' + file)
    return 'e2e/' + file
  })
}

interface JsonTest {
  projectName: string
  expectedStatus: string
  status: 'expected' | 'unexpected' | 'flaky' | 'skipped'
  annotations?: { type: string; description?: string }[]
  results?: { annotations?: { type: string; description?: string }[] }[]
}
interface JsonSuite {
  file: string
  specs?: { tests: JsonTest[] }[]
  suites?: JsonSuite[]
}

interface FileResult {
  passed: number
  flaky: number
  failed: number
  skipped: number
  reasons: Set<string>
}

/** Per spec file: its tests' outcomes and why the skipped ones skipped. */
export function results(report: { suites?: JsonSuite[] }): Map<string, FileResult> {
  const out = new Map<string, FileResult>()
  const visit = (s: JsonSuite) => {
    const file = basename(s.file)
    for (const spec of s.specs ?? []) {
      for (const t of spec.tests) {
        let r = out.get(file)
        if (!r) out.set(file, (r = { passed: 0, flaky: 0, failed: 0, skipped: 0, reasons: new Set() }))
        // Playwright also calls a test marked test.fail() an expected outcome.
        if (t.status === 'expected' && t.expectedStatus === 'passed') r.passed++
        else if (t.status === 'flaky') r.flaky++
        else if (t.status === 'unexpected' || t.status === 'expected') r.failed++
        else {
          r.skipped++
          const notes = [...(t.annotations ?? []), ...(t.results ?? []).flatMap((x) => x.annotations ?? [])]
          for (const a of notes) if (a.type === 'skip' && a.description) r.reasons.add(a.description)
        }
      }
    }
    for (const c of s.suites ?? []) visit(c)
  }
  for (const s of report.suites ?? []) visit(s)
  return out
}

/** A skipped test can hide behind passing tests in the same file. Check both cases and files. */
export function summary(tier: Tier, files: string[], res: Map<string, FileResult>) {
  const lines = [`### Browser specs, ${tier}`, '']
  if (tier === 'public') lines.push('**Partial check.** Loopback Anvil and Chromium, including a local side panel. No private relayer or store submissions.', '')
  if (tiers[tier].includes('flat-packages')) lines.push('Chromium and Firefox packages must refuse wallet access.', '')
  lines.push('| Spec file | Passed | Flaky | Failed | Skipped | Why skipped |', '|---|---:|---:|---:|---:|---|')
  const incomplete: string[] = []
  for (const f of files) {
    const name = basename(f, '.spec.ts')
    const r = res.get(basename(f))
    if (!r || !r.passed || r.failed || r.skipped || r.flaky || (tier === 'repeat' && r.passed !== REPETITIONS * 4)) incomplete.push(name)
    if (!r) {
      lines.push(`| ${name} | | | | | not run |`)
      continue
    }
    lines.push(`| ${name} | ${r.passed} | ${r.flaky} | ${r.failed} | ${r.skipped} | ${[...r.reasons].join('; ')} |`)
  }
  return { markdown: lines.join('\n') + '\n', incomplete }
}

function requireFile(path: string | undefined, what: string) {
  if (!path || !statSync(path, { throwIfNoEntry: false })?.isFile()) throw new Error(`Missing ${what}`)
}

export function preflight(tier: Tier, env: NodeJS.ProcessEnv) {
  if (tiers[tier].includes('flat-relay')) {
    const dir = env.RELAYER_DIR
    requireFile(dir && join(dir, 'scripts/flat-dev.mjs'), 'RELAYER_DIR with the reviewed relayer fixture.')
    if (realpathSync(join(dir!, 'winterlock/app')) !== realpathSync(app))
      throw new Error('The relayer must test this exact public checkout.')
  }
  if (tiers[tier].includes('flat-packages')) {
    for (const key of ['EXTENSION_DIR', 'FIREFOX_EXTENSION_DIR']) {
      const dir = env[key]
      requireFile(dir && join(dir, 'manifest.json'), `${key}/manifest.json`)
    }
  }
  if (tier === 'store') return
  requireFile(env.ANVIL ?? join(homedir(), '.foundry/bin/anvil'), 'anvil. Install Foundry or set ANVIL.')
  requireFile(join(app, '../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'), 'flat owner. Build the contracts with Forge.')
  requireFile(join(app, '../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeL2.sol/SafeL2.json'), 'Safe release. Run contracts/setup.sh.')
  for (const module of ['core_bg', 'admin_bg']) requireFile(join(app, `src/wasm/${module}.wasm`), 'WebAssembly. Run npm run wasm.')
}

async function main() {
  const [tier, ...args] = process.argv.slice(2)
  if (!['public', 'smoke', 'full', 'extension', 'store', 'repeat'].includes(tier) || (tier === 'repeat' && args.length) || args.some((a) => !/^--workers=[1-9]\d*$/.test(a))) {
    throw new Error('usage: node e2e/ci.ts public|smoke|full|extension|store [--workers=N] or node e2e/ci.ts repeat')
  }
  const mode = tier as Tier
  preflight(mode, process.env)
  const files = specs(mode)
  const selector = ['--project=local']
  if (mode === 'repeat') selector.push(`--repeat-each=${REPETITIONS}`, '--retries=0')
  const json = join(app, 'test-results', `ci-${tier}.json`)
  rmSync(json, { force: true })
  const run = spawnSync(
    process.execPath,
    [join(app, 'node_modules/@playwright/test/cli.js'), 'test', ...selector, '--forbid-only', '--reporter=list,html,json', `--output=test-results/${tier}`, ...args, ...files],
    {
      cwd: app,
      stdio: 'inherit',
      env: {
        ...process.env,
        PLAYWRIGHT_JSON_OUTPUT_FILE: json,
        PLAYWRIGHT_HTML_OUTPUT_DIR: join(app, 'playwright-report', tier),
        PLAYWRIGHT_HTML_OPEN: 'never',
      },
    },
  )
  if (run.error) throw run.error
  if (!existsSync(json)) throw new Error('No JSON report from Playwright')
  const report = JSON.parse(readFileSync(json, 'utf8'))
  const { markdown, incomplete } = summary(mode, files, results(report))
  if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, markdown)
  else console.log(markdown)
  if (incomplete.length) console.error(`::error::Missing, skipped, flaky or failed tests in ${incomplete.join(', ')}`)
  process.exitCode = run.status === 0 && !incomplete.length && !report.errors?.length ? 0 : 1
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) await main()
