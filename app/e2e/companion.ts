// The same QR strings that the camera reads, passed to a separate, disposable offline
// process. Each invocation restarts the phone. Neither test key enters the browser.
import { execFileSync } from 'node:child_process'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { getAddress, parseEther } from 'viem'
import { type Page, expect } from './fixtures'
import { PHONE, deviceRecord, havePhone, newAdminSeed, paste, phoneWithLog, stopUnlocking, sendToken, tid, useRelayer } from './admin'
import { FakeService } from './fake-service'
import { BOB, LocalChain, useLocalRpc } from './local'
import { TestRelayer, haveRelayerBuild } from './relayer'

export async function companionJourney(page: Page, baseURL: string, pairingMode: 'combined' | 'separate' = 'combined') {
  const combined = pairingMode === 'combined'
  if (!havePhone() || !haveRelayerBuild()) throw new Error('The companion journey needs the phone and relayer builds.')
  page.setDefaultTimeout(45_000)
  // A web reload discards the vault session. An extension reload retains it.
  const reload = page.reload.bind(page)
  const dir = mkdtempSync(join(tmpdir(), 'companion-'))
  const seed = newAdminSeed()
  const cold = (input = '', command = input ? 'cold-sign' : 'cold-setup') => execFileSync(PHONE, [command], {
    env: { PATH: process.env.PATH, ADMIN_SEED: seed, COMPANION_DIR: dir }, input,
  }).toString().trim()
  const chain = new LocalChain()
  const relayer = new TestRelayer()
  const request = async (action: string) => {
    const qr = tid(page, 'companion-request')
    await expect(qr).toHaveAttribute('data-action', action, { timeout: 30_000 })
    return (await qr.getAttribute('data-value'))!
  }
  try {
    await chain.fork('state')
    await relayer.start(chain)
    await new FakeService(chain.client() as any, await chain.client().getBlockNumber()).install(page)
    await useLocalRpc(page, baseURL, chain.url)
    await useRelayer(page, baseURL, relayer.url)
    await page.goto(`${baseURL}/#/`)
    await tid(page, 'go-setup').click()
    await tid(page, 'companion-phone').click()
    await paste(page, 'key-reader', cold())
    await tid(page, 'key-next').click()
    const wallet = tid(page, 'companion-pair-wallet')
    await expect(wallet).toHaveAttribute('data-chain', '11155111')
    const expectedSafe = getAddress((await wallet.getAttribute('data-safe'))!)
    if (!combined) await tid(page, 'companion-pair-separate').click()
    const pairing = (await tid(page, 'request-qr').getAttribute('data-value'))!
    let reply: string
    if (combined) {
      expect(pairing).toMatch(/^UR:WINTERLOCK-COMPANION-PAIR\//i)
      reply = cold(pairing, 'cold-pair')
      expect(reply).toMatch(/^UR:WINTERLOCK-COMPANION-PAIRED\//i)
      // A repeated scan after a restart must recover exactly the same two public answers.
      expect(cold(pairing, 'cold-pair') === reply).toBe(true)
    } else {
      expect(pairing).toMatch(/^UR:WINTERLOCK-ADMIN-REQUEST\//i)
      const signed = phoneWithLog(seed, join(dir, 'admin.log'), ['sign'], pairing)
      if ('refused' in signed) throw new Error(signed.refused)
      reply = signed.parts.join('\n')
    }
    await paste(page, 'answer-reader', reply)
    await expect(tid(page, 'owner-device')).toContainText('Companion only', { timeout: 30_000 })
    await expect(tid(page, 'go-move-admin')).toHaveCount(0)
    const dev = await deviceRecord(page)
    expect(dev).toMatchObject({ adminDevice: 'phone', txDevice: 'phone' })
    for (const field of ['seed', 'adminSeed', 'keptLeaves', 'sealed']) expect(dev).not.toHaveProperty(field)
    const records = () => page.evaluate(async () => {
      const db = await new Promise<IDBDatabase>((ok) => {
        const r = indexedDB.open('winterlock')
        r.onsuccess = () => ok(r.result)
      })
      const read = (store: string) => new Promise<any[]>((ok) => {
        const g = db.transaction(store).objectStore(store).getAll()
        g.onsuccess = () => ok(g.result)
      })
      const result = { trees: await read('trees'), uses: await read('uses') }
      db.close()
      return result
    })
    const paired = await records()
    expect(paired.uses).toHaveLength(0)
    expect(paired.trees).toHaveLength(combined ? 1 : 0)
    if (combined) {
      const tree = paired.trees[0]
      expect(tree).toMatchObject({ chain: 11155111, start: 0, device: dev.slot, generation: dev.setting })
      expect(getAddress(tree.safe)).toBe(expectedSafe)
      expect(tree.phoneEnroll).toMatch(/^0x[0-9a-f]+$/i)
      for (const field of ['salt', 'cache', 'sealed']) expect(tree).not.toHaveProperty(field)
    }
    await tid(page, 'make-own').click()
    await expect(tid(page, 'to-create')).toBeVisible({ timeout: 30_000 })
    const safe = getAddress((await tid(page, 'safe-address').getAttribute('data-value'))!)
    expect(safe).toBe(expectedSafe)
    await chain.setBalance(safe, parseEther('0.05'))
    await reload()
    const before = await chain.client().getBalance({ address: BOB })
    async function review() {
      await tid(page, 'new-transfer').click()
      await sendToken(page)
      await tid(page, 'to-input').fill(BOB)
      await tid(page, 'amount-input').fill('0.01')
      await tid(page, 'review').click()
    }
    await review()
    await tid(page, 'create-safe').click()
    let wrongReply = reply
    if (!combined) {
      wrongReply = cold(await request('enroll'))
      await paste(page, 'companion-reader', wrongReply)
    } else {
      // The relayer must receive the certificate saved at pairing without a second phone scan.
      await expect(tid(page, 'relayer-cost').or(tid(page, 'companion-request'))).toBeVisible({ timeout: 60_000 })
      await expect(tid(page, 'companion-request')).toHaveCount(0)
    }
    await expect(tid(page, 'relayer-cost')).toHaveAttribute('data-nonce', '0', { timeout: 60_000 })
    await tid(page, 'sign-send').click()
    await request('sign')
    // Neither a combined pairing nor a standalone enrollment can authorize a payment.
    await paste(page, 'companion-reader', wrongReply)
    await expect(tid(page, 'reader-refused')).toContainText(combined ? 'winterlock-companion-answer' : 'different request')
    await tid(page, 'companion-cancel').click()
    expect(await chain.client().getBalance({ address: BOB })).toBe(before)
    await page.goto(`${baseURL}/#/safe/11155111/${safe}`)
    await reload()
    await review()
    await tid(page, 'sign-send').click()
    const tx = await request('sign')
    const signature = cold(tx)
    expect(cold(tx) === signature).toBe(true)
    await paste(page, 'companion-reader', signature)
    await expect(tid(page, 'done')).toContainText('executed', { timeout: 60_000 })
    expect(await chain.client().getBalance({ address: BOB })).toBe(before + parseEther('0.01'))
    const after = await records()
    expect(after.uses).toHaveLength(1)
    expect(after.trees).toHaveLength(1)
    for (const field of ['salt', 'cache', 'sealed']) expect(after.trees[0]).not.toHaveProperty(field)
    if (combined) expect(after.trees[0].root).toBe(paired.trees[0].root)
    if (combined && baseURL.startsWith('http')) {
      // The dev app receives the same requests as an injected provider. The Safe itself checks
      // both replies before answerSite can deliver them. Separate interop tests use the Android signer.
      await page.goto(`${baseURL}/#/`)
      const send = async (method: string, params: unknown[]) => {
        await page.evaluate(`(async () => {
          const m = await import('/src/lib/dapp-ext.ts')
          const { activeProfile } = await import('/src/lib/profiles.ts')
          const { openDb } = await import('/src/lib/db.ts')
          const db = await openDb(indexedDB, (await activeProfile(indexedDB)).db)
          const origin = 'https://test.example'
          const site = { origin, chain: 11155111, safe: '${safe}', at: 0 }
          window.__answer = ''
          m.answerSite({ db }, { origin, tabId: null }, site, ${JSON.stringify(method)}, ${JSON.stringify(params)})
            .then(r => window.__answer = r, e => window.__answer = e.message).finally(() => db.close())
        })()`)
        await expect(tid(page, 'dapp-signature-more')).toContainText('Your phone’s key signs it.')
        await tid(page, 'dapp-sign').click()
        const qr = await request('message')
        await paste(page, 'companion-reader', cold(qr))
        await expect.poll(() => page.evaluate(() => (window as any).__answer), { timeout: 30_000 }).toMatch(/^0x[0-9a-f]{9000,}$/i)
        await page.goto(`${baseURL}/#/`)
      }
      await send('personal_sign', ['Sign in to Winterlock test', safe])
      await send('eth_signTypedData_v4', [safe, {
        primaryType: 'Mail', domain: { name: 'A dapp', version: '1', chainId: 11155111 },
        types: { Mail: [{name: 'to', type: 'address'}, {name: 'contents', type: 'string'}] },
        message: { to: safe, contents: 'Hello from a test page' },
      }])

      // Fresh browser and fresh offline state, with only the original disposable admin words.
      // Slot 1 is occupied, 2 and 3 are free. Recovery must actually retire slot 1.
      const ctx = await page.context().browser()!.newContext()
      const newDir = mkdtempSync(join(tmpdir(), 'phone-recovery-'))
      try {
        const next = await ctx.newPage()
        next.setDefaultTimeout(40_000)
        await new FakeService(chain.client() as any, await chain.client().getBlockNumber()).install(next)
        await useLocalRpc(next, baseURL, chain.url)
        await useRelayer(next, baseURL, relayer.url)
        await next.goto(`${baseURL}/#/`)
        await tid(next, 'go-setup').click()
        await tid(next, 'companion-phone').click()
        const phoneSetup = () => execFileSync(PHONE, ['cold-setup'], {
          env: { PATH: process.env.PATH, ADMIN_SEED: seed, COMPANION_DIR: newDir },
        }).toString().trim()
        const setup = phoneSetup()
        const code = setup.replace('WINTERLOCK-COMPANION-KEY/', 'WINTERLOCK-COMPANION-RECOVER/')
        await paste(next, 'key-reader', code)
        await expect(tid(next, 'recover-phone')).toBeVisible()
        await tid(next, 'key-next').click()
        await expect(tid(next, 'replace-slot-1')).toHaveAttribute('data-key', dev.publicKey)
        await expect(tid(next, 'replace-slot-2')).toHaveCount(0)
        await tid(next, 'replace-slot-1').click()
        await expect(tid(next, 'pair-replaces')).toContainText('Your phone’s key takes the place of the key in slot 1.')
        const req = (await tid(next, 'request-qr').getAttribute('data-value'))!
        expect(req).toMatch(/^UR:WINTERLOCK-ADMIN-REQUEST\//i)
        await expect(tid(next, 'companion-pair-wallet')).toHaveCount(0)
        const response = phoneWithLog(seed, join(newDir, 'admin.log'), ['sign'], req)
        if ('refused' in response) throw new Error(response.refused)
        // The chain can include each operation before the relayer observes it. Wait for
        // the relayer as well before asking it for enrollment, then for a quote including setup costs.
        const waitIncluded = async (path: string, submit: () => Promise<void>) => {
          const [response] = await Promise.all([
            next.waitForResponse(r => r.url() === relayer.url + path && r.request().method() === 'POST'),
            submit(),
          ])
          expect(response.ok()).toBe(true)
          const { id } = await response.json()
          await expect.poll(async () => (await relayer.get('/setup/' + id)).status, { timeout: 60_000 }).toBe('included')
        }
        await waitIncluded('/admin-operations/apply', () => paste(next, 'answer-reader', response.parts.join('\n')))
        await expect(tid(next, 'owner-device')).toContainText('Companion only', { timeout: 60_000 })
        await expect(tid(next, 'slot-1')).toContainText('your phone’s key')
        const restored = await deviceRecord(next)
        expect(restored).toMatchObject({ owner: dev.owner, slot: 1, setting: 2, txDevice: 'phone' })
        expect(restored.publicKey).not.toBe(dev.publicKey)
        await expect.poll(() => chain.client().getStorageAt({ address: getAddress(dev.owner), slot: '0x3' }), { timeout: 60_000 }).toBe(restored.publicKey)
        // A slot change alone is insufficient. Enroll a fresh tree and spend again from the same
        // Safe at its next nonce. The old tree and its one-time-use log stay on the retired device.
        const newAnswer = async (action: string) => {
          const qr = tid(next, 'companion-request')
          await expect(qr).toHaveAttribute('data-action', action, { timeout: 45_000 })
          const answer = execFileSync(PHONE, ['cold-sign'], {
            env: { PATH: process.env.PATH, ADMIN_SEED: seed, COMPANION_DIR: newDir },
            input: (await qr.getAttribute('data-value'))!,
          })
          await paste(next, 'companion-reader', answer.toString().trim())
        }
        await next.goto(`${baseURL}/#/join/${safe}`)
        await expect(tid(next, 'join-state')).toHaveAttribute('data-state', 'ready', { timeout: 30_000 })
        await expect(tid(next, 'join-keys')).toContainText('Your phone makes the next')
        await expect(tid(next, 'join-ask')).toHaveText('Set up your phone for your wallet')
        await tid(next, 'join-ask').click()
        await waitIncluded('/setup', () => newAnswer('enroll'))
        await expect(tid(next, 'join-state')).toHaveAttribute('data-state', 'joined', { timeout: 90_000 })
        await tid(next, 'open-safe').click()
        await tid(next, 'new-transfer').click()
        await sendToken(next)
        await tid(next, 'to-input').fill(BOB)
        await tid(next, 'amount-input').fill('0.002')
        await tid(next, 'review').click()
        await expect(tid(next, 'relayer-cost')).toHaveAttribute('data-nonce', '1', { timeout: 60_000 })
        await tid(next, 'sign-send').click()
        await newAnswer('sign')
        await expect(tid(next, 'done')).toContainText('executed', { timeout: 60_000 })
        expect(await chain.client().getBalance({ address: BOB })).toBe(before + parseEther('0.012'))

        // Password changes and local resets must not suggest deleting the phone’s keys.
        await next.goto(`${baseURL}/#/settings`)
        await tid(next, 'password-change').locator('summary').click()
        await expect(tid(next, 'password-change')).toContainText('Both signing keys stay on your phone.')
        await stopUnlocking(next)
        await tid(next, 'lock-now').click()
        await tid(next, 'forgot').locator('summary').click()
        await expect(tid(next, 'forgot-lead')).toContainText('Both signing keys stay on your phone.')
        await expect(tid(next, 'forget-all')).toContainText('delete the local pairing and settings')
        await tid(next, 'forget-all').press('Enter', { delay: 1_900 })
        await expect(tid(next, 'keys-deleted-what')).toContainText('Both signing keys stay on your phone.')
        await expect(tid(next, 'keys-deleted-slot')).toContainText('doesn’t remove your phone’s key')
        await expect(tid(next, 'keys-deleted-restore')).toHaveAttribute('data-to', `/setup/again/1/${restored.owner}`)
        expect(phoneSetup()).toBe(setup)
        expect(await chain.client().getStorageAt({ address: getAddress(dev.owner), slot: '0x3' })).toBe(restored.publicKey)
      } finally {
        await ctx.close()
        rmSync(newDir, { recursive: true, force: true })
      }
    }
  } finally {
    relayer.stop()
    chain.stop()
    rmSync(dir, { recursive: true, force: true })
  }
}
