// Send's routes (app.tsx; screens/send.tsx, sendRoute), under /safe/{chain}/{safe}/send. Each acts
// on the network its route names, `chain` (#195: all networks to see, one network to act): Send's
// list on the network the account's Home acts on; its form on the network of the token row picked,
// in the list or on a token's page. Where that is another network than the Home's, the route names
// the Home's network too (`home`), so Send's list, the way back and the way home after it stay on
// the account's Home, and nothing but the transfer acts on the token's network. The transaction's
// screen a team Safe's transfer leads to ("See it") names it the same way (txPage), and so does a
// replacement, on the network of the transaction it replaces (sendReplace).

import type { Address } from 'viem'

/** Send's list on `safe`, on `chain`, at `nonce` where one is chosen: a replacement's, on the network
 * of the transaction it replaces; `home` as sendPick's. */
export const sendList = (chain: number, safe: Address, nonce?: number, home?: number) => `/safe/${chain}/${safe}/send${nonce !== undefined ? `/${nonce}` : ''}${homeOf(chain, home)}`

/** The Home's network after a form's route, where it is another than the one the form acts on. */
const homeOf = (chain: number, home?: number) => (home !== undefined && home !== chain ? `/home/${home}` : '')

/** Send's form on `token` (null: the network's ETH) on `chain`, the token row's network, picked in
 * the list; `home`: the network the account's Home acts on, where it is another. */
/** The payment that waits, signed, on its own screen: the wallet's pending payment, or the play
 * page's sent when gas is low. */
export const sendWaiting = (chain: number, safe: Address) => `${sendList(chain, safe)}/waiting`

export const sendPick = (chain: number, safe: Address, token: Address | null, nonce?: number, home?: number) => `${sendList(chain, safe, nonce)}/pick/${token ?? 'native'}${homeOf(chain, home)}`

/** Send's form on `token` on `chain`, the token's network, from the token's page; `home` as
 * sendPick's. */
export const sendToken = (chain: number, safe: Address, token: Address | null, home?: number) => `/safe/${chain}/${safe}/send/token/${token ?? 'native'}${homeOf(chain, home)}`

/** The transaction screen of `hash` on `chain`, the network it acts on; `home` as sendPick's, so its
 * way back leads to the account's Home (app.tsx; screens/transaction.tsx, TxScreen). */
export const txPage = (chain: number, safe: Address, hash: string, home?: number) => `/safe/${chain}/${safe}/tx/${hash}${homeOf(chain, home)}`

/** A replacement at `nonce` on `chain`, the network of the transaction pending there (Replace…,
 * screens/replace-cancel.tsx): the form filled in from the transfer `hash`, or the list at that nonce
 * where it isn't one; `home` as sendPick's, so its way back leads to the account's Home. */
export const sendReplace = (chain: number, safe: Address, nonce: number, hash?: string, home?: number) => `${sendList(chain, safe, nonce)}${hash ? `/${hash}` : ''}${homeOf(chain, home)}`
