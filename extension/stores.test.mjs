import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import assert from 'node:assert/strict'

const read = file => readFileSync(new URL(file, import.meta.url), 'utf8')

test('device and wallet pages cannot direct visitors to signer downloads or a flasher', () => {
  for (const route of ['.', 'privacy', '../wallet', '../board', '../hardware-wallet', '../android/site']) {
    const page = read(route + '/index.html')
    assert.doesNotMatch(page, /data-store=|data-release-download|navigator\.serial|esptool|flash\.js/i, route)
    assert.doesNotMatch(page, /(?:href|src)=["'][^"']*(?:chromewebstore|addons\.mozilla|\/releases\/|\.(?:apk|zip|bin|xpi)\b)/i, route)
  }
  assert.match(read('index.html'), /signing is unavailable/i)
  assert.match(read('../board/index.html'), /firmware installation.*disabled/i)
  assert.match(read('../android/site/index.html'), /signing is disabled/i)
})

test('the local exercise, privacy and Android status pages stay linked', () => {
  assert.match(read('../wallet/index.html'), /href="\.\.\/extension\/"/)
  assert.match(read('index.html'), /href="privacy\/"/)
  assert.match(read('index.html'), /href="\.\.\/signer\/"/)
  assert.match(read('../hardware-wallet/index.html'), /href="\.\.\/signer\/"/)
  assert.match(read('privacy/index.html'), /href="\.\.\/#chrome"/)
  assert.match(read('index.html'), /id="chrome"/)
})
