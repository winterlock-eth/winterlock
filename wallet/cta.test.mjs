import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import assert from 'node:assert/strict'

const { browserFor } = createRequire(import.meta.url)('./cta.js')
const wallet = readFileSync(new URL('index.html', import.meta.url), 'utf8')

const chromeWin = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36'
const chromeMac = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36'
const brand = (...names) => names.map(name => ({ brand: name, version: '131' }))

const cases = [
  // Chromium on a computer
  ['Chrome', 'chrome', { userAgent: chromeWin, brands: brand('Google Chrome', 'Chromium', 'Not_A Brand') }],
  ['Chrome, user agent only', 'chrome', { userAgent: chromeMac }],
  ['Chrome on ChromeOS', 'chrome', { userAgent: 'Mozilla/5.0 (X11; CrOS x86_64 14541.0.0) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36' }],
  ['Brave', 'chrome', { userAgent: chromeWin, brands: brand('Brave', 'Chromium', 'Not_A Brand') }],
  ['Edge', 'chrome', { userAgent: chromeWin + ' Edg/131.0.0.0', brands: brand('Microsoft Edge', 'Chromium', 'Not_A Brand') }],
  ['Arc', 'chrome', { userAgent: chromeMac, brands: brand('Chromium', 'Not_A Brand') }],
  ['Opera', 'chrome', { userAgent: chromeWin + ' OPR/115.0.0.0', brands: brand('Opera', 'Chromium', 'Not_A Brand') }],
  ['Chromium brands with a user agent that names no browser', 'chrome', { userAgent: 'Mozilla/5.0', brands: brand('Chromium') }],
  // Firefox on a computer
  ['Firefox on Windows', 'firefox', { userAgent: 'Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:133.0) Gecko/20100101 Firefox/133.0' }],
  ['Firefox on a Mac', 'firefox', { userAgent: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10.15; rv:133.0) Gecko/20100101 Firefox/133.0' }],
  ['Firefox on Linux', 'firefox', { userAgent: 'Mozilla/5.0 (X11; Linux x86_64; rv:133.0) Gecko/20100101 Firefox/133.0' }],
  // Safari and unknown browsers
  ['Safari on a Mac', 'other', { userAgent: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.1 Safari/605.1.15' }],
  ['an empty user agent', 'other', { userAgent: '' }],
  ['nothing known', 'other', undefined],
  // Phones and tablets
  ['Safari on an iPhone', 'mobile', { userAgent: 'Mozilla/5.0 (iPhone; CPU iPhone OS 18_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.1 Mobile/15E148 Safari/604.1', touchPoints: 5 }],
  ['Chrome on an iPhone', 'mobile', { userAgent: 'Mozilla/5.0 (iPhone; CPU iPhone OS 18_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) CriOS/131.0.6778.73 Mobile/15E148 Safari/604.1', touchPoints: 5 }],
  ['Firefox on an iPhone', 'mobile', { userAgent: 'Mozilla/5.0 (iPhone; CPU iPhone OS 18_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) FxiOS/133.0 Mobile/15E148 Safari/605.1.15', touchPoints: 5 }],
  ['an iPad that says so', 'mobile', { userAgent: 'Mozilla/5.0 (iPad; CPU OS 18_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.1 Mobile/15E148 Safari/604.1', touchPoints: 5 }],
  ['an iPad asking for the desktop site', 'mobile', { userAgent: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.1 Safari/605.1.15', touchPoints: 5 }],
  ['Chrome on an Android phone', 'mobile', { userAgent: 'Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36', brands: brand('Google Chrome', 'Chromium', 'Not_A Brand'), mobile: true }],
  ['Chrome on an Android tablet, which reports mobile as false', 'mobile', { userAgent: 'Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36', brands: brand('Google Chrome', 'Chromium', 'Not_A Brand'), mobile: false }],
  ['a phone known only from userAgentData', 'mobile', { userAgent: chromeWin, brands: brand('Chromium'), mobile: true }],
  ['Firefox on Android', 'mobile', { userAgent: 'Mozilla/5.0 (Android 15; Mobile; rv:133.0) Gecko/133.0 Firefox/133.0' }],
  ['Samsung Internet', 'mobile', { userAgent: 'Mozilla/5.0 (Linux; Android 14; SM-S921B) AppleWebKit/537.36 (KHTML, like Gecko) SamsungBrowser/26.0 Chrome/122.0.0.0 Mobile Safari/537.36' }],
]

for (const [name, expected, input] of cases) {
  test(`${name}: ${expected}`, () => assert.equal(browserFor(input), expected))
}

test('without JavaScript: Chrome leads, Firefox and every option under "Other browsers"', () => {
  const chrome = wallet.indexOf('data-store="chrome" href="../extension/#chrome"')
  const firefox = wallet.indexOf('data-store="firefox" href="../extension/#firefox"')
  const hint = wallet.indexOf('<span class="disclosure__link">Other browsers</span>')
  assert.ok(chrome > 0 && hint > chrome && firefox > hint)
  assert.match(wallet, /<a class="btn btn--primary" data-store="chrome"/)
  assert.match(wallet, /<a class="btn btn--secondary" data-store="firefox"/)
  assert.ok(wallet.indexOf('href="../extension/">All install options') > firefox)
  assert.match(wallet, /data-cta-runs hidden>/)
  assert.match(wallet, /data-cta-mobile hidden>/)
  assert.ok(wallet.includes('<script src="cta.js"></script>'))
})
