// Populate only the output copies, after the release ZIP and production network checks pass.
import { readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'

const listings = {
  chrome: /^https:\/\/chromewebstore\.google\.com\/detail\/(?:[a-z0-9-]+\/)?[a-p]{32}\/?$/,
  firefox: /^https:\/\/addons\.mozilla\.org\/(?:[a-z]{2,3}(?:-[a-zA-Z]+)?\/)?firefox\/addon\/[a-zA-Z0-9_-]+\/?$/,
}

function replaceOnce(page, marker, value) {
  if (page.split(marker).length !== 2) throw new Error('Expected one store placeholder: ' + marker)
  return page.replace(marker, () => value)
}

export function renderStores({ stores = {} }, wallet, extension) {
  for (const key of Object.keys(stores)) {
    if (!Object.hasOwn(listings, key)) throw new Error('Unknown store: ' + key)
  }
  for (const [browser, pattern] of Object.entries(listings)) {
    const url = stores[browser]
    if (url == null) continue
    if (typeof url !== 'string' || !pattern.test(url)) throw new Error('Invalid listing URL for ' + browser)
    const attr = `data-store="${browser}" href="`
    const link = attr + url + '"'
    wallet = replaceOnce(wallet, attr + '../extension/#' + browser + '"', link)
    extension = replaceOnce(extension, attr + '#' + browser + '"', link)
    if (browser === 'chrome') {
      extension = replaceOnce(extension, '<!-- chrome-listing -->',
        `<p class="prose"><a href="${url}">Open the Chrome Web Store</a> and choose <b>Add to Chrome</b>. Pin Winterlock to open the side panel.</p>`)
    } else {
      extension = replaceOnce(extension, '<p class="prose" data-firefox-status>The Firefox listing is pending. The ZIP above is for Chrome.</p>',
        `<p class="prose"><a href="${url}">Open Firefox Add-ons</a> and choose <b>Add to Firefox</b>.</p>`)
    }
  }
  return { wallet, extension }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , releaseFile, output] = process.argv
  const paths = ['wallet', 'extension'].map(name => join(output, name, 'index.html'))
  const pages = renderStores(JSON.parse(readFileSync(releaseFile, 'utf8')), ...paths.map(p => readFileSync(p, 'utf8')))
  writeFileSync(paths[0], pages.wallet)
  writeFileSync(paths[1], pages.extension)
}
