// What a page hears when the panel closes while it holds the page's request (extension/content.js):
// a transaction may be signed and sent by then, so it is never asked again by itself, and the page
// isn't told to try again.
import { readFileSync } from 'node:fs'
import { expect, it } from 'vitest'

const NONE = 'Could not establish connection. Receiving end does not exist.'
const LOST = 'A listener indicated an asynchronous response by returning true, but the message channel closed before a response was received'

/** content.js on a page, `send` answering its messages to the extension; asks it `method`. */
async function asked(method: string, send: (m: { type: string }) => Promise<unknown>) {
  const messages: { type: string }[] = []
  let hear!: (e: unknown) => void
  const answer = new Promise<any>((resolve) => {
    const win = {
      addEventListener: (t: string, f: (e: unknown) => void) => { if (t === 'message') hear = f },
      postMessage: (m: { id?: number }) => { if (m.id === 1) resolve(m) },
    }
    const api = { runtime: { onMessage: { addListener() {} }, sendMessage: (m: { type: string }) => { messages.push(m); return send(m) } } }
    const source = readFileSync(new URL('../extension/content.js', import.meta.url), 'utf8')
    new Function('globalThis', 'chrome', 'window', 'document', 'location', 'addEventListener', source)({}, api, win, { addEventListener() {} }, { origin: 'https://site.example' }, () => {})
    const target = /TO_CONTENT = '([^']+)'/.exec(source)![1]
    hear({ source: win, data: { target, id: 1, method, params: [] } })
  })
  return { answer: await answer, messages: messages.filter((m) => m.type === 'winterlock:dapp').length }
}

it('the panel closes with a transaction in it: asked once, and the page hears to check the wallet, not to try again', async () => {
  const { answer, messages } = await asked('eth_sendTransaction', async (m) => {
    if (m.type === 'winterlock:dapp') throw new Error(LOST)
    return { opened: true }
  })
  expect(messages).toBe(1)
  expect(answer.error).toMatchObject({ code: -32000, message: expect.stringMatching(/may have been signed.*[Cc]heck/) })
  expect(answer.error.message).not.toMatch(/try again/)
})

it('no panel open: as before, the page hears that Winterlock isn’t open', async () => {
  for (const send of [async () => { throw new Error(NONE) }, async () => undefined]) {
    const { answer } = await asked('eth_sendTransaction', send)
    expect(answer.error).toMatchObject({ code: 4900, message: expect.stringMatching(/isn’t open/) })
  }
})
