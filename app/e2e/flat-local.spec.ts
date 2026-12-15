// Exercise the same end-to-end entry points used outside CI, each in a
// separate process so no server, unlocked session or test account is shared.
import { execFileSync } from 'node:child_process'
import { test } from '@playwright/test'

for (const [command, story] of [
  ['flat:wallet', 'side panel enrollment, locking, ETH review and recovery after lost submission'],
  ['flat:extension', 'site permission, message signing and ERC-1271 verification'],
  ['flat:browser', 'encrypted profile and one-time payments'],
  ['flat:chains:test', 'independent chains and guardian recovery'],
]) {
  test(story, () => {
    execFileSync('npm', ['run', command], { stdio: 'inherit', timeout: 280_000 })
  })
}
