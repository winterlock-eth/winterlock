#!/usr/bin/env bash
# The browser talks to the Rust phone stand-in and a relayer on a local Sepolia simulation.
set -euo pipefail
test -x target/release/examples/phone
test -f "${RELAYER_BUILD:?need the relayer build for the payment checks}"
export E2E_FORK_URL=state
cd app
rc=0
npx --no-install playwright test --project=local e2e/companion.spec.ts --reporter=json \
  > "${RUNNER_TEMP:?}/signer-payments.json" || rc=$?
node --input-type=module <<'JS'
import fs from 'node:fs'
const {stats, errors} = JSON.parse(fs.readFileSync(process.env.RUNNER_TEMP + '/signer-payments.json'))
console.log(stats)
fs.writeFileSync(process.env.RUNNER_TEMP + '/payment-summary.json', JSON.stringify(stats))
if (stats.expected < 2 || stats.skipped || stats.unexpected || stats.flaky || errors.length) process.exit(1)
JS
exit "$rc"
