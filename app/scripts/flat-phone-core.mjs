// The offline phone for a side panel's test: the signer app's own Rust core
// (android/testtool/examples/signer_phone.rs). Codes pass as text.
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdirSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import { expect } from '@playwright/test'
import { el } from './flat-panel.mjs'

const root = join(import.meta.dirname, '../..')

/** Builds the phone's core, or finds it built, and returns its path. It signs for the local chains;
 * `shipped`: as it ships, for the test networks only. The first build takes minutes. */
export function buildPhone(shipped = false) {
  const target = join(root, 'target', ...shipped ? ['signer-shipped'] : [])
  execFileSync('cargo', ['build', '--locked', '--quiet', '--release', '--target-dir', target, '-p', 'winterlock-admin-tool', '--example', 'signer_phone',
    ...shipped ? [] : ['--features', 'winterlock-admin/flat-prototype']], { cwd: root, stdio: 'inherit' })
  return join(target, 'release/examples/signer_phone')
}

/** A phone that keeps its state in `dir`, beside `panel()`, the side panel open now. */
export async function phoneCore(dir, panel, core = buildPhone()) {
  mkdirSync(dir)
  const run = (mode, input = '') => {
    const { status, stdout, stderr } = spawnSync(core, [mode, dir], { input, encoding: 'utf8' })
    expect(stderr).toBe('')
    expect(status).toBe(0)
    return stdout.trim().split('\n')
  }
  const admin = await import('../src/wasm/admin.js')
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
  const paste = async (reader, lines) => {
    const inside = id => `document.querySelector('[data-testid="${reader}"] [data-testid="${id}"]')`
    await panel().until(`${inside('reader-paste')} !== null`, reader)
    await panel().eval(`${inside('reader-paste')}.closest('details').open = true`)
    await panel().eval(`${inside('reader-paste')}.value = ${JSON.stringify(lines.join('\n'))}\n${inside('reader-paste')}.dispatchEvent(new Event('input', { bubbles: true }))`)
    await panel().eval(`${inside('reader-paste-read')}.click()`, true)
  }
  /** Scans the open request until the phone has all of it: its bytes, and its codes. */
  const scan = async () => {
    const seen = new Set()
    const answer = new admin.Answer()
    await panel().until(el('signer-request') + ' !== null', 'the request’s code', 90_000)
    await expect.poll(async () => {
      const text = await panel().eval(el('signer-request') + '.dataset.value')
      seen.add(text)
      return JSON.parse(answer.take(text)).done
    }, { intervals: [100], timeout: 60_000 }).toBe(true)
    return { bytes: Buffer.from(answer.bytes()).toString('hex'), codes: [...seen] }
  }
  /** The phone's owner approves a scanned request: the reply's codes. */
  const sign = ({ codes }) => run('sign', codes.join('\n'))
  const read = reply => paste('signer-reader', reply)
  const closed = () => panel().until(el('signer-request') + ' === null', 'the reply', 60_000)
  return {
    scan, sign, read, closed,
    /** Hands the setup code over. */
    pair: () => paste('signer-setup-reader', run('setup')),
    /** What the phone warned of before the last approval. */
    warnings: () => readFileSync(join(dir, 'warnings'), 'utf8'),
    /** The wallet's own Safe as the phone derived it for the last approval. Empty on a local chain. */
    safe: () => readFileSync(join(dir, 'safe'), 'utf8'),
    /** Signs a request the panel doesn't show, given as its bytes: the reply's bytes. */
    answer(request) {
      const code = new admin.RequestCode(request)
      const answer = new admin.Answer()
      for (const line of run('sign', Array.from({ length: code.parts() }, () => code.next()).join('\n'))) answer.take(line)
      return answer.bytes()
    },
    /** The whole exchange: scan, approve, read the reply. */
    async approve() {
      const request = await scan()
      await read(sign(request))
      await closed()
      return request.bytes
    },
  }
}
