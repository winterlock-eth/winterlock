// A request's codes out and the reply's codes back through the WebAssembly the app loads, with the
// stand-in phone between them.
import { readFileSync } from 'node:fs'
import qrcode from 'qrcode-generator'
import { type Hex, hexToBytes } from 'viem'
import { beforeAll, describe, expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { flatMember } from '../src/lib/flat-address'
import { flatBootstrap } from '../src/lib/flat-bootstrap'
import { type PhoneAsk, askPhone, exchanges } from '../src/lib/signer-exchange'
import { signerRequest } from '../src/lib/signer-request'
import { lock } from '../src/lib/vault'
import * as admin from '../src/wasm/admin.js'
import { directCore, freshDb, wasm } from './flat-helpers'
import { phoneReply, testKey } from './signer-phone'

const core = directCore()
const manager = testKey(wasm, 'leanSphincsF', 1)
const { owner } = flatMember(manager.public)
const { plan, stamp } = flatBootstrap(11155111, owner, manifest.profiles.leanSphincsF.id as Hex, manager.public)
const request = (enable = true) => signerRequest({
  kind: 'configure', chain: 11155111, genesis: manager.public, plan, stamp, profile: 'd6', enable,
  signer: { profile: 'leanSphincsF', material: manager.public }, deadline: BigInt(Math.floor(Date.now() / 1000)) + 3600n,
})

/** The codes of a message, as the phone shows them. */
function* codes(message: Uint8Array) {
  const code = new admin.RequestCode(message)
  for (;;) yield code.next()
}
function show(ask: PhoneAsk, message: Uint8Array) {
  for (const text of codes(message)) if (ask.take(text).done) return
}

beforeAll(() => {
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
})

describe('the exchange with the signer phone', () => {
  it('shows the exact request and returns only a checked reply', async () => {
    const { db } = await freshDb()
    const asked = request()
    exchanges.set(db, async ask => {
      const phone = new admin.Answer()
      while (!JSON.parse(phone.take(ask.next())).done) { /* the phone scans on */ }
      expect(phone.bytes()).toEqual(hexToBytes(asked.bytes))
      await expect(ask.check()).rejects.toThrow('isn’t in yet')
      // codes that aren't a reply to this request: refused, and the reader goes on
      expect(() => ask.take('https://example.org')).toThrow('signer app')
      const other = request(false)
      const wrong = await phoneReply(core, other, [manager])
      expect(() => show(ask, wrong)).toThrow('different request')
      expect(() => show(ask, hexToBytes(asked.bytes))).toThrow('signer app’s reply')
      const good = await phoneReply(core, asked, [manager])
      const bad = good.slice()
      bad[100] ^= 1
      show(ask, bad)
      await expect(ask.check()).rejects.toThrow('doesn’t hold')
      show(ask, good)
      return ask.check()
    })
    const reply = await askPhone({ db, core }, asked)
    expect(reply.proofs).toHaveLength(1)
    expect(reply.proofs[0].op).toBe(0)
  })

  it('needs an open dialog, and an unlocked wallet before and after', async () => {
    const { db } = await freshDb()
    await expect(askPhone({ db, core }, request())).rejects.toThrow('Open and unlock')
    exchanges.set(db, async ask => {
      show(ask, await phoneReply(core, ask.request, [manager]))
      const reply = await ask.check()
      await lock(db)
      return reply
    })
    await expect(askPhone({ db, core }, request())).rejects.toThrow('locked')
    let shown = false
    exchanges.set(db, async () => { shown = true; throw new Error('shown') })
    await expect(askPhone({ db, core }, request())).rejects.toThrow('locked')
    expect(shown).toBe(false)
  })

  it('draws codes the reader reads, as ui.tsx draws them', () => {
    const code = new admin.RequestCode(new Uint8Array(24_576).fill(7))
    expect(code.parts()).toBe(123)
    for (let i = 0; i < 3; i++) {
      const text = code.next()
      const q = qrcode(0, 'M')
      q.addData(text, 'Alphanumeric')
      q.make()
      const n = q.getModuleCount()
      expect((n - 17) / 4).toBeLessThanOrEqual(15)
      const side = (n + 8) * 4
      const grey = new Uint8Array(side * side).map((_, at) => {
        const x = Math.floor((at % side) / 4) - 4
        const y = Math.floor(at / side / 4) - 4
        return x >= 0 && y >= 0 && x < n && y < n && q.isDark(y, x) ? 20 : 235
      })
      expect(admin.scan(grey, side, side)).toEqual([text])
    }
  })
})
