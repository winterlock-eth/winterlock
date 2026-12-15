// Send's amount (lib/send-amount.ts, screens/send.tsx; Max's notes of 15 Dec): the share slider's
// stops and the amount each sets, dollars and back, the amount field's two steps down, Send's
// routes, and the looks the play page compares (lib/send-looks.ts).
import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import { putSetting } from '../src/lib/db'
import { LONG_WEIGHT, POSTER_WEIGHT, amountAt, amountFieldClass, dollarsOf, shareOf, snapShare, tokensFor, unitsOf, usdFor } from '../src/lib/send-amount'
import { FIRST_LOOKS, LOGO_PLACE_KEY, SLIDER_LOOKS, SLIDER_LOOK_KEY, sendLooks } from '../src/lib/send-looks'
import { sendList, sendPick, sendRoute } from '../src/screens/send'
import { freshDb } from './helpers'

const ETH = 18n
const eth = (n: string) => unitsOf(n, Number(ETH))!

describe('the share slider', () => {
  it('takes a stop, or 0, within three points of it, and keeps any other share whole', () => {
    expect([0, 2, 3, 4, 22, 28, 29, 49, 52, 74.4, 96, 97, 99.6, 100].map(snapShare)).toEqual([0, 0, 0, 4, 25, 25, 29, 50, 50, 75, 96, 100, 100, 100])
    expect([-5, 140].map(snapShare)).toEqual([0, 100])
  })

  it('sets a share of the balance rounded down to six digits, and Max all of it exactly', () => {
    const balance = eth('1.234567890123456789')
    expect(amountAt(balance, 25, 18)).toBe('0.308641')
    expect(amountAt(balance, 50, 18)).toBe('0.617283')
    expect(amountAt(balance, 75, 18)).toBe('0.925925')
    expect(amountAt(balance, 100, 18)).toBe('1.234567890123456789')
    expect(amountAt(balance, 0, 18)).toBe('')
    expect(amountAt(0n, 50, 18)).toBe('')
    expect(amountAt(320_000000n, 25, 6)).toBe('80')
    // six digits, rounded down: never more than the share
    expect(amountAt(1_234_567_000000n, 50, 6)).toBe('617,283')
  })

  it('shows a typed amount as its share of the balance, 100 at and past all of it', () => {
    const balance = eth('0.42')
    expect(shareOf('0.21', balance, 18)).toBe(50)
    expect(shareOf('0.315', balance, 18)).toBe(75)
    expect(shareOf('0.42', balance, 18)).toBe(100)
    expect(shareOf('5', balance, 18)).toBe(100)
    expect(shareOf('0.4199999999', balance, 18)).toBeLessThan(100)
    for (const text of ['', 'abc', '1.2.3']) expect(shareOf(text, balance, 18)).toBe(0)
    expect(shareOf('1', null, 18)).toBe(0)
    expect(shareOf('1', 0n, 18)).toBe(0)
  })
})

describe('dollars and back', () => {
  it('reads dollars as typed, commas aside, and nothing else', () => {
    expect([dollarsOf('812.4'), dollarsOf('1,200'), dollarsOf('.5'), dollarsOf('0')]).toEqual([812.4, 1200, 0.5, 0])
    for (const text of ['', '.', '$5', '1e3', '-1', '1.2.3']) expect(dollarsOf(text)).toBeNull()
  })

  it('turns dollars into the token rounded down to six digits, within its decimals', () => {
    expect(tokensFor('500', 3214.37, 18)).toBe('0.155551')
    expect(tokensFor('100', 0.9999, 6)).toBe('100.01')
    expect(tokensFor('1,000', 1.0002, 6)).toBe('999.8')
    expect(tokensFor('0', 3214.37, 18)).toBe('0')
    expect(tokensFor('', 3214.37, 18)).toBe('')
    expect(tokensFor('abc', 3214.37, 18)).toBe('')
    // less than the token's smallest unit: nothing
    expect(tokensFor('0.000001', 3214.37, 6)).toBe('')
    expect(tokensFor('5', 0, 18)).toBe('')
  })

  it('values a token amount in dollars, two decimals, as a person types them', () => {
    expect(usdFor('0.21', 18, 3214.37)).toBe('675.02')
    expect(usdFor('1,200', 6, 1)).toBe('1200.00')
    expect(usdFor('x', 6, 1)).toBeNull()
  })
})

describe('the amount field', () => {
  it('keeps the poster size while the figure and its unit fit 288 px, then steps down twice', () => {
    const step = (figure: string, unit: string) => amountFieldClass(figure, unit).replace('poster__figure', '').trim() || 'poster'
    expect([step('0.01', 'ETH'), step('12345', 'ETH'), step('1000', 'USDC'), step('1500', 'FROST')]).toEqual(['poster', 'poster', 'poster', 'poster'])
    expect([step('0.1234', 'ETH'), step('10000', 'USDC'), step('12345678', 'ETH'), step('1,500', 'FROST')]).toEqual(Array(4).fill('poster__figure--long'))
    expect([step('123456789', 'ETH'), step('1,234.567', 'USDC'), step('0.308641972530864197', 'ETH')]).toEqual(Array(3).fill('poster__figure--longer'))
    // dollars: the "$" leads and counts one
    expect([step('812.40', '$'), step('1,234.56', '$'), step('12,345,678.90', '$')]).toEqual(['poster', 'poster__figure--long', 'poster__figure--longer'])
    expect([POSTER_WEIGHT, LONG_WEIGHT]).toEqual([13, 20])
  })
})

describe('Send’s routes', () => {
  const token = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
  it('opens the list, the form on a token from its page or the list, and a replacement', () => {
    expect(sendRoute([])).toEqual({})
    expect(sendRoute(['7'])).toEqual({ nonce: 7 })
    expect(sendRoute(['7', `0x${'ab'.repeat(32)}`])).toEqual({ nonce: 7, replaces: `0x${'ab'.repeat(32)}` })
    expect(sendRoute(['token', 'native'])).toEqual({ token: null, from: 'token' })
    expect(sendRoute(['token', token.toLowerCase()])).toEqual({ token, from: 'token' })
    expect(sendRoute(['pick', 'native'])).toEqual({ token: null, from: 'list' })
    expect(sendRoute(['3', 'pick', token])).toEqual({ nonce: 3, token, from: 'list' })
    // anything else: the list
    expect(sendRoute(['pick', 'nonsense'])).toEqual({})
    expect(sendRoute(['token'])).toEqual({})
  })

  it('writes the list’s and the picked token’s routes as it reads them', () => {
    const safe = getAddress('0x7b71987e5462951527235a1567f6fc6cf32a37cc')
    expect(sendList(1, safe)).toBe(`/safe/1/${safe}/send`)
    expect(sendPick(1, safe, null)).toBe(`/safe/1/${safe}/send/pick/native`)
    expect(sendPick(1, safe, token, 4)).toBe(`/safe/1/${safe}/send/4/pick/${token}`)
    expect(sendRoute(sendPick(1, safe, token, 4).split('/').slice(5))).toEqual({ nonce: 4, token, from: 'list' })
  })
})

describe('the looks the play page compares', () => {
  it('takes the first of each where none is set, the three sliders with "all"', async () => {
    const { db } = await freshDb()
    expect(await sendLooks(db)).toEqual(FIRST_LOOKS)
    expect(FIRST_LOOKS).toEqual({ sliders: ['track'], logo: 'head' })
    await putSetting(db, SLIDER_LOOK_KEY, 'chars')
    await putSetting(db, LOGO_PLACE_KEY, 'balance')
    expect(await sendLooks(db)).toEqual({ sliders: ['chars'], logo: 'balance' })
    await putSetting(db, SLIDER_LOOK_KEY, 'all')
    await putSetting(db, LOGO_PLACE_KEY, 'nowhere')
    expect(await sendLooks(db)).toEqual({ sliders: SLIDER_LOOKS, logo: 'head' })
  })
})
