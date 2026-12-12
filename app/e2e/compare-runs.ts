// Compare like-for-like Playwright JSON runs. Review renamed or moved cases explicitly.
// Ignore suite labels and source locations so formatting and describe() edits do not count.
import { readFileSync } from 'node:fs'
import { pathToFileURL } from 'node:url'

interface Suite {
  file: string
  specs?: {
    title: string
    tests: { projectName: string; expectedStatus: string; status: string }[]
  }[]
  suites?: Suite[]
}

interface Report {
  suites: Suite[]
  errors?: unknown[]
}

function inventory(report: Report) {
  const cases: string[] = []
  const problems: string[] = []
  if (report.errors?.length) problems.push(`${report.errors.length} run errors`)
  function visit(suite: Suite) {
    for (const spec of suite.specs ?? []) {
      for (const test of spec.tests) {
        const name = `${test.projectName || 'default'} / ${suite.file} / ${spec.title}`
        cases.push(name)
        if (test.status !== 'expected' || test.expectedStatus !== 'passed') problems.push(name)
      }
    }
    suite.suites?.forEach(visit)
  }
  report.suites.forEach(visit)
  if (!cases.length) throw new Error('Empty Playwright report')
  return { cases, problems }
}

export function compareRuns(before: Report, after: Report) {
  const baseline = inventory(before)
  if (baseline.problems.length) throw new Error('Use a clean passing baseline')
  const current = inventory(after)
  // Two groups in the same file may share a title. Match each occurrence only once.
  const missing = [...baseline.cases]
  const added: string[] = []
  for (const name of current.cases) {
    const index = missing.indexOf(name)
    if (index < 0) added.push(name)
    else missing.splice(index, 1)
  }
  return { missing, added, problems: current.problems }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const paths = process.argv.slice(2)
  if (paths.length !== 2) throw new Error('Usage: node e2e/compare-runs.ts baseline.json current.json')
  const [before, after] = paths.map(path => JSON.parse(readFileSync(path, 'utf8')))
  const result = compareRuns(before, after)
  for (const [label, names] of Object.entries(result)) {
    console.log(`${label} (${names.length})`)
    for (const name of names) console.log(`  ${name}`)
  }
  if (result.missing.length || result.problems.length) process.exitCode = 1
}
