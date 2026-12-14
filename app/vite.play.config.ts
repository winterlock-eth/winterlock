// The play server (npm run play): the app's screens in named states, for design work (README,
// "Play"). Development only: the page exists only here, served at / by the middleware below, so
// `vite build` and the extension never see it. On top of the app's own config:
//   - the core's workers run src/play/serve.ts, the stand-in core, in place of src/core/serve.ts:
//     no WebAssembly is needed, and a WebAssembly module not built (src/wasm/) fails only when used;
//   - lib/extension.ts takes the page for the extension's side panel once src/play/chrome.ts has
//     installed its stand-in `chrome`;
//   - the stand-ins in test/ run in the browser: 'vitest' is src/play/vitest.ts, and 'node:fs'
//     reads the one file they read;
//   - /__play-notes keeps the notes typed beside each state: GET answers them, POST saves them to
//     play-notes.json and, readable, play-notes.md (both ignored by git);
//   - /__play-decisions answers play-decisions.json (ignored by git), the open decisions the page
//     lists (src/play/decisions.ts), as it is on disk; 404 where there is none. GET only;
//   - __PLAY_BUILD__: the app's version (package.json) and the branch and commit this checkout is on
//     as the server starts, for the bar and the stand-in manifest (src/play/chrome.ts).
import { execFileSync } from 'node:child_process'
import { appendFileSync, existsSync, readFileSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { type ConfigEnv, type Plugin, defineConfig, mergeConfig } from 'vite'
import app from './vite.config'

const at = (p: string) => fileURLToPath(new URL(p, import.meta.url))
const SERVE = at('src/core/serve.ts')
const EXTENSION = at('src/lib/extension.ts')
const IN_EXTENSION = /export const inExtension = \(\) =>[^\n]*/
const NOTES = at('play-notes.json')
const NOTES_MD = at('play-notes.md')
const DECISIONS = at('play-decisions.json')

const PAGE = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="color-scheme" content="light">
<title>Winterlock play</title>
<link rel="icon" href="/icons/icon.svg" type="image/svg+xml">
</head>
<body>
<div id="app"></div>
<script type="module" src="/src/play/main.tsx"></script>
</body>
</html>
`

function play(): Plugin {
  return {
    name: 'winterlock-play',
    apply: 'serve',
    enforce: 'pre',
    configureServer(server) {
      // what a browser did with a state (src/play/main.tsx, report): one JSON line each
      server.middlewares.use('/__play-log', (req, res) => {
        let body = ''
        req.on('data', (c) => (body += c))
        req.on('end', () => {
          appendFileSync(at('play-log.jsonl'), body.replace(/\n/g, ' ') + '\n')
          res.end('ok')
        })
      })
      server.middlewares.use('/__play-notes', (req, res) => {
        if (req.method !== 'POST') {
          res.setHeader('content-type', 'application/json')
          res.end(existsSync(NOTES) ? readFileSync(NOTES, 'utf8') : '{}')
          return
        }
        let body = ''
        req.on('data', (c) => (body += c))
        req.on('end', () => {
          try {
            const { notes, md } = JSON.parse(body)
            writeFileSync(NOTES, JSON.stringify(notes, null, 2))
            writeFileSync(NOTES_MD, String(md))
            res.end('saved')
          } catch (e) {
            res.statusCode = 400
            res.end(String(e))
          }
        })
      })
      server.middlewares.use('/__play-decisions', (req, res) => {
        if (req.method !== 'GET' && req.method !== 'HEAD') {
          res.statusCode = 405
          res.setHeader('allow', 'GET, HEAD')
          res.end()
          return
        }
        if (!existsSync(DECISIONS)) {
          res.statusCode = 404
          res.end('no play-decisions.json')
          return
        }
        res.setHeader('content-type', 'application/json')
        res.setHeader('cache-control', 'no-store')
        res.end(readFileSync(DECISIONS, 'utf8'))
      })
      server.middlewares.use(async (req, res, next) => {
        const path = (req.url ?? '').split('?')[0]
        if (path !== '/' && path !== '/play.html') return next()
        try {
          res.setHeader('content-type', 'text/html')
          res.end(await server.transformIndexHtml(req.url ?? '/', PAGE))
        } catch (e) {
          next(e)
        }
      })
    },
    async resolveId(source, importer, options) {
      if (source === 'vitest') return at('src/play/vitest.ts')
      if (source === 'node:fs') return '\0play:fs'
      if (!importer || source.startsWith('\0')) return null
      const r = await this.resolve(source, importer, { ...options, skipSelf: true })
      if (r && r.id.split('?')[0] === SERVE) return at('src/play/serve.ts')
      if (!r && /\/wasm\/[a-z]+\.js$/.test(source)) return '\0play:no-wasm'
      return r
    },
    load(id) {
      if (id === '\0play:fs') {
        const files = { 'safe_libs_canonical.json': readFileSync(at('../signer/tests/vectors/safe_libs_canonical.json'), 'utf8') }
        return `const files = ${JSON.stringify(files)}
export function readFileSync(u) {
  const f = files[String(u).split('/').pop()]
  if (f === undefined) throw new Error('the play server has no file ' + u + ' (vite.play.config.ts)')
  return f
}`
      }
      if (id === '\0play:no-wasm')
        return `const none = () => { throw new Error('The play page runs without the WebAssembly (npm run wasm builds it for npm run dev).') }
export default none
export const initSync = none`
    },
    transform(code, id) {
      if (id.split('?')[0] !== EXTENSION) return
      if (!IN_EXTENSION.test(code)) throw new Error('src/lib/extension.ts has no one-line `export const inExtension = () =>` any more: update vite.play.config.ts')
      return code.replace(IN_EXTENSION, 'export const inExtension = () => (globalThis as any).__WINTERLOCK_PLAY_PANEL__ === true')
    },
  }
}

const git = (...args: string[]) => execFileSync('git', args, { cwd: at('.'), encoding: 'utf8' }).trim()

export default defineConfig(async (env: ConfigEnv) =>
  mergeConfig(await app(env), {
    plugins: [play()],
    define: {
      __PLAY_BUILD__: JSON.stringify({
        version: JSON.parse(readFileSync(at('package.json'), 'utf8')).version,
        branch: git('rev-parse', '--abbrev-ref', 'HEAD'),
        commit: git('rev-parse', '--short', 'HEAD'),
      }),
    },
    optimizeDeps: { entries: ['src/play/main.tsx', 'src/play/serve.ts'] },
    // the builds' outputs in this folder aren't watched, so `npm run build` or `npm run extension`
    // doesn't reload the page; a rebuilt WebAssembly (src/wasm/, which the play page doesn't need)
    // shows after a restart
    // no hot updates: a page open on a state keeps the code it loaded, so edits made while someone
    // reads it (they reset the stand-in session, and the state shows the locked screen) wait for
    // the next reload or state
    server: { host: '127.0.0.1', port: 5190, strictPort: true, hmr: false, watch: { ignored: ['dist', 'dist-extension', 'release-extension', 'playwright-report', 'src/wasm'].map((d) => `${at(d)}/**`) } },
  }),
)
