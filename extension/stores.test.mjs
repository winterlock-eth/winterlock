import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { renderStores } from './stores.mjs'

const read = file => readFileSync(new URL(file, import.meta.url), 'utf8')
const extension = read('index.html')
const wallet = read('../wallet/index.html')
const chrome = 'https://chromewebstore.google.com/detail/winterlock/abcdefghijklmnopabcdefghijklmnop'
const firefox = 'https://addons.mozilla.org/en-US/firefox/addon/winterlock-test/'

test('unpublished listings lead to matching browser instructions without publishing a ZIP', () => {
  assert.deepEqual(renderStores({}, wallet, extension), { wallet, extension })
  for (const browser of ['chrome', 'firefox']) {
    assert.ok(wallet.includes(`href="../extension/#${browser}"`))
    assert.ok(extension.includes(`id="${browser}"`))
  }
  assert.match(extension, /disabled data-release-download/)
  assert.match(extension, /Load Temporary Add-on/)
  assert.doesNotMatch(extension, /Edge|Brave/)
})

for (const stores of [{ chrome }, { firefox }, { chrome, firefox }]) {
  test('published links for ' + Object.keys(stores).join(' and '), () => {
    const pages = renderStores({ stores }, wallet, extension)
    for (const browser of ['chrome', 'firefox']) {
      assert.ok(pages.wallet.includes(`data-store="${browser}" href="${stores[browser] ?? '../extension/#' + browser}"`))
      assert.ok(pages.extension.includes(`data-store="${browser}" href="${stores[browser] ?? '#' + browser}"`))
    }
    assert.equal(pages.extension.includes('listing is pending'), !stores.firefox)
    assert.equal(pages.extension.includes('Add to Firefox'), !!stores.firefox)
    assert.equal(pages.extension.includes('Add to Chrome'), !!stores.chrome)
    assert.ok(pages.extension.includes('<!-- release-details -->'))
  })
}

test('misconfigured or missing listing targets fail the build', () => {
  for (const stores of [{ chrome: firefox }, { firefox: chrome }, { firefox: 'https://addons.mozilla.org.example/firefox/addon/abc/' },
                        { firefox: firefox + '" extra="' }, { chrome: '' }, { chromium: chrome }]) {
    assert.throws(() => renderStores({ stores }, wallet, extension), /Invalid listing|Unknown store/)
  }
  assert.throws(() => renderStores({ stores: { chrome } }, '', extension), /placeholder/)
  assert.throws(() => renderStores({ stores: { firefox } }, wallet, extension + extension), /placeholder/)
})
