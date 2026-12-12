// Frames the side panel's pictures for the Chrome Web Store (extension/store/): each picture as a
// 1280x800 screenshot, the panel at the right as Chrome shows it and a caption at the left, and the
// 440x280 promotional tile. The pictures come from e2e/store-shots.spec.ts (STORE_SHOTS=<dir>).
// Renders with Playwright's Chromium, like scripts/make-icons.mjs.
//
//   node scripts/store-images.mjs <the pictures' folder>     writes extension/store/images/
import { mkdirSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import { chromium } from '@playwright/test'

const from = process.argv[2]
if (!from) throw new Error('usage: node scripts/store-images.mjs <the folder e2e/store-shots.spec.ts wrote>')
const out = new URL('../extension/store/images/', import.meta.url).pathname
mkdirSync(out, { recursive: true })

const b64 = (path) => readFileSync(path).toString('base64')
const root = new URL('../../', import.meta.url).pathname
const tokens = readFileSync(join(root, 'design/tokens.css'), 'utf8').replace(
  /url\('\.\.\/fonts\/([\w-]+\.woff2)'\)/g,
  (_, name) => `url(data:font/woff2;base64,${b64(join(root, 'fonts', name))})`,
)
const mark = readFileSync(join(root, 'docs/brand/mark.svg'), 'utf8').replace(/<style>.*?<\/style>/s, '')
const lockup = `<div class="brand">${mark}Winterlock</div>`
const icon = `data:image/png;base64,${b64(new URL('../extension/icons/icon-32.png', import.meta.url).pathname)}`

/** The screenshots, in the listing's order: the picture's file and its caption. */
const SHOTS = [
  {
    file: 'home',
    title: 'Your Safe, in the side panel',
    text: 'Balances, transfers and the sites you connect, next to the page you’re on.',
  },
  {
    file: 'quote',
    title: 'Check before you sign',
    text: 'The relayer quotes its fee first. This browser signs with a one-time key, and the relayer sends the transaction.',
  },
  {
    file: 'switcher',
    title: 'One signer, several Safes',
    text: 'Make a Safe of your own or join a team’s. Switch between them at the top.',
  },
  {
    file: 'owner',
    title: 'Manage your signing keys',
    text: 'See which devices can sign. Use your admin key to pair a new browser or remove an old one.',
  },
  {
    file: 'welcome',
    title: 'Hash-based signatures for Safe',
    text: 'Your Winterlock signer checks signatures designed to resist attacks from quantum computers.',
  },
]

const page = (body, w, h) => `<!doctype html><html><head><meta charset="utf-8"><style>
${tokens}
* { box-sizing: border-box; margin: 0; }
html, body { width: ${w}px; height: ${h}px; overflow: hidden; }
body { font-family: "Atkinson Next", sans-serif; color: var(--ink); background: var(--stratum-snow); }
.shot { display: grid; grid-template-columns: 1fr 401px; height: 800px; }
.text { padding: 64px 72px; display: flex; flex-direction: column; }
.brand { display: flex; align-items: center; gap: 12px; font: 700 34px var(--font-display); letter-spacing: -.035em; }
.brand svg { width: 40px; height: 40px; }
.brand .ink { fill: currentColor; }
.brand .lamp { fill: var(--state-amber); }
.kicker, .foot { font: 500 17px var(--font-mono); letter-spacing: .06em; text-transform: uppercase; }
.kicker { margin-top: auto; margin-bottom: 24px; color: var(--stratum-sky); }
h1 { font: 650 76px/1.04 var(--font-display); letter-spacing: -.04em; max-width: 14ch; text-wrap: balance; }
p.lede { margin-top: 28px; font-size: 26px; line-height: 1.45; max-width: 26ch; color: var(--ink-muted); }
.foot { margin-top: auto; font-size: 17px; color: var(--ink-muted); }
.panel { background: #fff; border-left: 1px solid #c9cdcc; box-shadow: -8px 0 32px rgba(19, 21, 23, 0.10); display: flex; flex-direction: column; }
.panel .bar { height: 48px; flex: none; display: flex; align-items: center; gap: 10px; padding: 0 16px; font: 600 15px "Atkinson Next", sans-serif; color: #3c4043; border-bottom: 1px solid #dadce0; }
.panel .bar img { width: 16px; height: 16px; }
.panel .bar .x { margin-left: auto; color: #5f6368; font-size: 18px; }
.panel .view { flex: 1; overflow: hidden; display: flex; justify-content: center; background: var(--stratum-snow); }
.panel .view img { width: 100%; height: auto; object-fit: contain; object-position: top; display: block; align-self: flex-start; }
</style></head><body>${body}</body></html>`

const browser = await chromium.launch()
const ctx = await browser.newContext({ viewport: { width: 1280, height: 800 }, deviceScaleFactor: 1 })
const p = await ctx.newPage()
for (const [i, s] of SHOTS.entries()) {
  const shot = `data:image/png;base64,${b64(join(from, `${s.file}.png`))}`
  await p.setContent(
    page(
      `<div class="shot">
        <div class="text">
          ${lockup}
          <p class="kicker">Browser extension</p>
          <h1>${s.title}</h1>
          <p class="lede">${s.text}</p>
          <p class="foot">Winterlock / Safe wallets</p>
        </div>
        <div class="panel">
          <div class="bar"><img src="${icon}" alt=""><span>Winterlock</span><span class="x">✕</span></div>
          <div class="view"><img src="${shot}" alt=""></div>
        </div>
      </div>`,
      1280,
      800,
    ),
  )
  await p.evaluate(() => document.fonts.ready)
  const name = `screenshot-${i + 1}-${s.file}.png`
  await p.screenshot({ path: join(out, name) })
  console.log(`wrote extension/store/images/${name}`)
}

// the small promotional tile: the lockup on the dark nameplate colour, and one line
await p.setViewportSize({ width: 440, height: 280 })
await p.setContent(
  page(
    `<div style="width:440px;height:280px;background:var(--stratum-sky);color:white;padding:44px 40px;display:flex;flex-direction:column">
      ${lockup}
      <p style="margin-top:auto;font-size:27px;line-height:1.25;font-weight:400;letter-spacing:-0.01em">Hash-based signing for your Safe wallet</p>
    </div>`,
    440,
    280,
  ),
)
await p.evaluate(() => document.fonts.ready)
await p.screenshot({ path: join(out, 'promo-small-440x280.png') })
console.log('wrote extension/store/images/promo-small-440x280.png')
await browser.close()
