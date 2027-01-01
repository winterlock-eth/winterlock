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

test('the wallet, privacy and Android pages stay linked', () => {
  assert.match(read('../wallet/index.html'), /href="\.\.\/extension\/"/)
  assert.match(read('index.html'), /href="privacy\/"/)
  assert.match(read('index.html'), /href="\.\.\/signer\/"/)
  assert.match(read('../hardware-wallet/index.html'), /href="\.\.\/signer\/"/)
  assert.match(read('privacy/index.html'), /href="\.\.\/#chrome"/)
  assert.match(read('index.html'), /id="chrome"/)
})

test('the Android page links to its build instructions and microphone disclosure', () => {
  const signer = read('../android/site/index.html')
  assert.match(signer, /Signing is disabled in the standard Android app/)
  assert.match(signer, /docs\/companion\.md#pair-the-local-extension/)
  assert.match(signer, /href="\.\.\/extension\/privacy\/#h-audio"/)
  const privacy = read('privacy/index.html')
  assert.match(privacy, /id="h-audio"/)
  assert.match(privacy, /microphone access/)
})

test('product pages and the documentation overview describe the wallet independently of test fixtures', () => {
  const pages = ['../index.html', '../wallet/index.html', '../hardware-wallet/index.html',
    '../security/index.html', '../proof/index.html', '../how-it-works/index.html',
    '../compare/index.html', '../about/index.html', '../freeze/index.html', '../freeze-or-fork/index.html',
    '../docs-site/index.html', '../docs-site/findings/index.html', '../docs-site/glossary/index.html', '../board/index.html',
    '../exposure/index.html', 'index.html', 'privacy/index.html', '../android/site/index.html',
    '../app/index.html', '../app/public/manifest.webmanifest', '../README.md',
    '../docs/overview.md', '../docs/README.md']
  const fixtureCopy = /\b(?:local (?:Anvil only|wallet(?: exercise)?|candidate)|disposable (?:Safe|accounts?|keys?)|research prototype|testnet only|Sepolia only|test funds only)\b/i
  for (const page of pages) {
    const text = read(page).replace(/<!--[^]*?-->/g, '').replace(/<[^>]+>/g, ' ').replace(/\s+/g, ' ')
    assert.doesNotMatch(text, fixtureCopy, page)
    for (const tag of read(page).match(/<meta\b[^>]+>/gi) ?? []) assert.doesNotMatch(tag, fixtureCopy, page)
  }
})
