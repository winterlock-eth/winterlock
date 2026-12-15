// Browser regression gates. Public branches and PRs run an explicit subset without the private
// relayer. Trusted runs require the relayer and run all the requested tests without skips.
// The extension tier excludes live WalletConnect. Live Sepolia and store screenshots are separate.
//
// In app/: node e2e/ci.ts public|smoke|full|extension|store [--workers=N] or node e2e/ci.ts repeat
// For all offline browser checks together, see scripts/regression.sh.

import { spawnSync } from 'node:child_process'
import { appendFileSync, existsSync, readFileSync, readdirSync, rmSync, statSync } from 'node:fs'
import { homedir } from 'node:os'
import { basename, dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const app = join(here, '..')

const PUBLIC = ['flat-local', 'flat-lock', 'flat-release']
const SMOKE = [
  'lock', 'services', 'earlier-setup', 'message-guards', 'admin-board', 'admin-setup',
  'companion',
  'admin-solo',
  'admin-queues',
  'replace-cancel',
  'recipient-checks',
  'approval-guards',
  'admin-find-safes',
  'readable-calls',
  'admin-checked-queue',
  'admin-switcher',
  'queue-trust',
]
// Issue #95 needs a quiet host, independent of the full suite. Tag just one case per file.
const REPEAT = ['admin-batch', 'admin-checked-queue', 'admin-ops']
const REPETITIONS = 10
type Tier = 'public' | 'smoke' | 'full' | 'extension' | 'store' | 'repeat'

function installed(tier: Tier) {
  return tier === 'extension' || tier === 'store'
}

/** Use the Playwright configs for discovery. Non-extension files may be added without editing CI. */
export function specs(tier: Tier, ignore: RegExp[], extension: RegExp): string[] {
  const all = readdirSync(here)
    .filter((f) => f.endsWith('.spec.ts') && !f.endsWith('-live.spec.ts'))
    .filter((f) => f !== 'store-shots.spec.ts' && f !== 'extension-walletconnect.spec.ts')
    .filter((f) => (installed(tier) ? extension.test(f) : !ignore.some((r) => r.test(f))))
    // Only the regression build enables the virtual board and phone companion.
    .filter((f) => tier !== 'store' || (f !== 'extension.spec.ts' && f !== 'extension-companion.spec.ts'))
    .map((f) => f.slice(0, -'.spec.ts'.length))
  const names = tier === 'public' ? PUBLIC : tier === 'smoke' ? SMOKE : tier === 'repeat' ? REPEAT : all
  if (tier === 'store' && (!names.includes('extension-firefox') || !names.includes('extension-recovery'))) {
    throw new Error('Store checks require Firefox and Chromium recovery coverage')
  }
  if (!names.length) throw new Error(`No specs for ${tier}`)
  for (const n of names) if (!all.includes(n)) throw new Error(`No spec e2e/${n}.spec.ts in ${tier}`)
  return names.map((n) => `e2e/${n}.spec.ts`)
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
  if (installed(tier)) lines.push('Chromium and Firefox on the local chain. Live WalletConnect runs separately.', '')
  lines.push('| Spec file | Passed | Flaky | Failed | Skipped | Why skipped |', '|---|---:|---:|---:|---:|---|')
  const incomplete: string[] = []
  for (const f of files) {
    const name = basename(f, '.spec.ts')
    const r = res.get(basename(f))
    if (!r || !r.passed || r.failed || r.skipped || r.flaky || (tier === 'repeat' && r.passed !== REPETITIONS)) incomplete.push(name)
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
  if (tier !== 'public') requireFile(env.RELAYER_BUILD, 'RELAYER_BUILD. Set it to the private relayer’s dist/relayer.js.')
  requireFile(env.ANVIL ?? join(homedir(), '.foundry/bin/anvil'), 'anvil. Install Foundry or set ANVIL.')
  if (tier === 'public') {
    requireFile(join(app, '../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'), 'flat owner. Build the contracts with Forge.')
    requireFile(join(app, '../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeL2.sol/SafeL2.json'), 'Safe release. Run contracts/setup.sh.')
    requireFile(join(app, 'src/wasm/core_bg.wasm'), 'WebAssembly. Run npm run wasm.')
    return
  }
  requireFile(join(app, '../target/release/examples/phone'), 'phone example. Run cargo build --release -p winterlock-admin-tool --example phone.')
  if (installed(tier)) {
    for (const key of ['EXTENSION_DIR', 'FIREFOX_EXTENSION_DIR']) {
      const dir = env[key]
      requireFile(dir && join(dir, 'manifest.json'), `${key}/manifest.json`)
    }
  }
}

async function main() {
  const [tier, ...args] = process.argv.slice(2)
  if (!['public', 'smoke', 'full', 'extension', 'store', 'repeat'].includes(tier) || (tier === 'repeat' && args.length) || args.some((a) => !/^--workers=[1-9]\d*$/.test(a))) {
    throw new Error('usage: node e2e/ci.ts public|smoke|full|extension|store [--workers=N] or node e2e/ci.ts repeat')
  }
  const mode = tier as Tier
  preflight(mode, process.env)
  const config = (await import(pathToFileURL(join(app, 'playwright.config.ts')).href)).default
  const packages = (await import(pathToFileURL(join(app, 'playwright.extension.config.ts')).href)).default
  const ignore = config.projects.find((p: { name: string }) => p.name === 'local').testIgnore
  const files = specs(mode, [ignore].flat(), packages.testMatch)
  const selector = mode === 'public' ? ['--config=playwright.flat.config.ts'] : installed(mode) ? ['--config=playwright.extension.config.ts'] : ['--project=local']
  if (mode === 'repeat') {
    selector.push('--grep=@issue-95$', '--workers=2', `--repeat-each=${REPETITIONS}`, '--retries=0')
  }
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
        WINTERLOCK_REGRESSION: '1',
        E2E_FORK_URL: 'state',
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
