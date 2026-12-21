import { readFileSync, readdirSync } from 'node:fs'
import { test } from 'node:test'
import assert from 'node:assert/strict'

// The wallet is offered as early access: a page asks for a sign-up on Telegram, never an install.
const root = new URL('../', import.meta.url)
const read = file => readFileSync(new URL(file, root), 'utf8')
const channel = 'https://t.me/+GKAAp6racJ85ZDIy'
const says = 'You sign up by following our channel on Telegram.'
const signUp = kind => `<a class="btn btn--${kind}" href="${channel}" rel="noopener noreferrer">Sign up for early access</a>`
const follow = `<a class="btn btn--secondary" href="${channel}" rel="noopener noreferrer">Follow on Telegram</a>`
const findings = readdirSync(new URL('exposure/findings/', root)).filter(f => f.endsWith('.html')).map(f => 'exposure/findings/' + f)
const pages = ['index.html', 'wallet/index.html', 'extension/index.html', 'extension/privacy/index.html',
  'hardware-wallet/index.html', 'board/index.html', 'android/site/index.html', 'security/index.html', 'proof/index.html',
  'how-it-works/index.html', 'compare/index.html', 'about/index.html', 'watch/index.html',
  'research/index.html', 'research/safe-study/index.html', 'research/after-the-fork/index.html',
  'docs-site/index.html', 'docs-site/findings/index.html', 'docs-site/glossary/index.html',
  'freeze/index.html', 'freeze-or-fork/index.html', 'exposure/index.html', ...findings]

for (const page of ['wallet/index.html', 'extension/index.html', 'hardware-wallet/index.html']) {
  test(`${page}: early access leads, Follow on Telegram beside it, and a line says how`, () => {
    const main = read(page).split('<main>')[1].split('</main>')[0]
    const buttons = main.match(/<a class="btn [^>]*>[^<]*<\/a>/g)
    assert.deepEqual(buttons.slice(0, 2), [signUp('primary'), follow])
    assert.ok(main.indexOf(says) > main.indexOf(follow))
  })
}

test('every sign-up opens the Telegram channel, on a page that says so', () => {
  const found = pages.filter(page => read(page).includes('Sign up for early access'))
  assert.deepEqual(found, ['index.html', 'wallet/index.html', 'extension/index.html', 'hardware-wallet/index.html', 'freeze-or-fork/index.html'])
  for (const page of found) {
    const html = read(page)
    assert.equal(html.split('Sign up for early access').length - 1,
      html.split(signUp('primary')).length + html.split(signUp('secondary')).length - 2, page)
    assert.ok(html.includes(says), page)
  }
})

test('no page offers an install, and none outside extension/ links to its browsers', () => {
  for (const page of pages) {
    const html = read(page)
    assert.doesNotMatch(html, /Get it for|All install options|Get the wallet|Get Winterlock|chromewebstore|addons\.mozilla/i, page)
    if (!page.startsWith('extension/')) assert.doesNotMatch(html, /extension\/#(?:chrome|firefox)/, page)
  }
})

test('the findings lead to the wallet, not to the extension', () => {
  for (const page of findings) assert.doesNotMatch(read(page), /href="\.\.\/\.\.\/extension\//, page)
})

test('no form sends anything to another server', () => {
  for (const page of pages) {
    for (const form of read(page).match(/<form\b[^>]*>/g) ?? []) assert.doesNotMatch(form, /method=|action="(?:https?:|mailto:)/i, page)
  }
})

test('the Wallet page carries no status phrases', () => {
  assert.doesNotMatch(read('wallet/index.html'), /test networks only|small amounts|local candidate|Anvil/i)
})
