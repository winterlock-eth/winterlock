// DefiLlama's price API (lib/prices.ts), as coins.llama.fi answers it (13 Dec 2026), from fixed
// data: for the unit tests and the play page (src/play/world.ts). Each coin asked that `usd` names
// is answered; `days` gives a coin's price on each day of a history from its first, a missing value
// leaving that day out of the answer, as the service does for a day it has no price for.

import { type Coin, PRICE_API } from '../src/lib/prices'
import { type Endpoint, json } from './chain-stand-in'

export interface PriceData {
  usd: Partial<Record<Coin, number>>
  pct?: Partial<Record<Coin, number>>
  days?: Partial<Record<Coin, (number | undefined)[]>>
}

export class PriceStandIn implements Endpoint {
  /** the URLs asked, in order */
  readonly asked: string[] = []
  constructor(public data: PriceData) {}

  handles(url: string): boolean {
    return url.startsWith(`${PRICE_API}/`)
  }

  async handle(url: string): Promise<Response> {
    this.asked.push(url)
    const u = new URL(url)
    const [, kind, ...rest] = u.pathname.split('/')
    const coins = decodeURIComponent(rest.at(-1) ?? '').split(',') as Coin[]
    const out: Record<string, unknown> = {}
    for (const c of coins) {
      const usd = this.data.usd[c]
      if (usd === undefined) continue
      const symbol = c.split(':')[1].toUpperCase()
      if (kind === 'prices' && rest[0] === 'current') out[c] = { price: usd, symbol, timestamp: Math.floor(Date.now() / 1000), confidence: 0.99 }
      else if (kind === 'percentage') {
        if (this.data.pct?.[c] !== undefined) out[c] = this.data.pct[c]
      } else if (kind === 'chart') {
        const start = Number(u.searchParams.get('start'))
        const span = Number(u.searchParams.get('span'))
        const days = this.data.days?.[c] ?? []
        const prices = Array.from({ length: span }, (_, i) => ({ timestamp: start + i * 86_400, price: days[i] })).filter((p) => p.price !== undefined)
        out[c] = { symbol, confidence: 0.99, prices }
      } else return json({ message: 'not found' }, 404)
    }
    return json({ coins: out })
  }
}
