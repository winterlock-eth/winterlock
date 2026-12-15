// Every service outside this browser that Winterlock talks to, with what it gets and whether the
// member can switch it off (Settings, "Outside services"). A feature that talks to a new service
// adds it here first, with a switch, and asks `serviceOn` before each request: nothing reaches a
// service the list doesn't name. The extension's privacy page (extension/privacy/) names the same
// services with the same facts, in the same order: a change here changes it there too.

import { enabledChains } from './chains'
import { putSetting, setting } from './db'

/** The extension's privacy page, as the store listings name it (extension/store/README.md). */
export const PRIVACY_PAGE = 'https://winterlock.eth.limo/extension/privacy/'

export interface OutsideService {
  id: string
  /** its title in the list: the service's own name */
  name: string
  /** one sentence, shown first: what it gets from this browser, and when */
  gets: string
  /** a switchable service: the sentence shown first while it is off, in place of `gets` */
  getsOff?: string
  /** the rest, behind a fold: each fact in a sentence or two, with its subject (the relayer's:
   * what it does, under its heading) */
  more: string[]
  /** whether the member can switch it off here; if not, `instead` says so */
  switchable: boolean
  /** a switchable service is on until switched off (true), or off until switched on (false) */
  defaultOn: boolean
  /** a service that can't be switched off: says so, and what the member can do instead */
  instead?: string
  /** the part of Settings where it is chosen instead, and the words of the link there */
  chosenAt?: { at: 'networks' | 'relayer'; label: string }
  /** what stops working while it is off: starts lower-case, after "While it is off:" */
  whenOff?: string
  /** Safe's service: what being off means for a key tree made before the relayer-first rule, said
   * after `whenOff` only while this browser holds one (holdsTreeBeforeRule, stale.ts) */
  whenOffBeforeRule?: string
  /** the relayer: what the default relayer keeps, and for how long, under its own heading after
   * `more`; Settings says at the top of the fold when the member has named another relayer */
  defaultKeeps?: string[]
}

export const SAFE_SERVICE_ID = 'safe-service'
/** 4byte.directory, for names of functions no bundled list names (lib/selectors.ts) */
export const SELECTOR_SERVICE_ID = 'selector-names'
/** DefiLlama's price API, for Home's values in dollars (lib/prices.ts) */
export const PRICE_SERVICE_ID = 'prices'
/** The gateways of ENS names kept offchain (EIP-3668), for a name typed into Send (lib/ens.ts,
 * ensAddress). The names shown for addresses never ask one. */
export const ENS_GATEWAYS_ID = 'ens-gateways'

const host = (u: string) => {
  try {
    return new URL(u).host
  } catch {
    return u
  }
}

export const SERVICES: OutsideService[] = [
  {
    id: 'rpc',
    name: 'Ethereum node (RPC)',
    gets: 'Gets the addresses the app reads and each transaction before you sign it, whenever the app reads the chain.',
    more: [
      'The app reads your Winterlock signer and your Safes through it: addresses, balances, nonces, events, the tokens they hold, and what a site you connect asks to read.',
      'On a chain with ENS, the app looks up through it, and through it only, the names of the addresses a transaction or message shows, so the node learns those addresses before you sign, also when you then don’t.',
      // lib/ens.ts, ensAddress: Ethereum's ENS for each main network (NAME_CHAINS), the code check for
      // an address not set for the network sent on
      'When you type an ENS name into Send’s “To” on a main network, the app looks up its address through Ethereum’s node, whichever network you send on, so that node learns the name and the network. Where the name has no address set for your network, the app takes its address for every network, or else its Ethereum address, and asks Ethereum’s node and your network’s whether that address holds a contract.',
      'Before you sign or confirm a transaction, the app has the node run it on the chain’s current state, to list the balance changes it would make, so the node sees that transaction before you sign it, also when you then don’t.',
      // the Networks test (settings.tsx, runsAhead): the chains in use only, others when asked; the
      // public default, where the member chose another endpoint, only when asked too
      'When Settings opens, the endpoints of the chains you use also get one test call that carries nothing of yours, to see whether they can run a transaction ahead of time.',
      'When you click “Search the chain” under Find your Safes, the app searches past blocks through it for your Winterlock signer’s address.',
      `By default it is a public node: ${enabledChains()
        .map((c) => `${host(c.defaultRpc)} on ${c.name}`)
        .join('; ')}.`,
    ],
    switchable: false,
    defaultOn: true,
    instead: 'It can’t be switched off.',
    chosenAt: { at: 'networks', label: 'Choose your own endpoint' },
  },
  {
    id: 'relayer',
    name: 'The relayer',
    gets: 'Gets each transaction and admin operation as you sign it, with its signatures; most of its queue can be read by anyone.',
    more: [
      'It sets your Winterlock signer up in your Safes, quotes its fee, and sends your Safes’ transactions to the chain.',
      'For that it gets your Safes’ and your Winterlock signer’s addresses, your Winterlock signer’s admin operations, and the transactions you approve with their signatures, and keeps them in its queue, so that co-signers can confirm, no one-time key signs twice, and a browser of yours can read your admin operations before it pairs.',
      // the background's count (lib/waiting-badge.ts, extension/background.js: WAIT_EVERY)
      'The app also asks it for your Safes’ pending transactions when it reads their queues; in the extension, while Safe’s Transaction Service is on, also every 5 minutes, for the count on its toolbar icon.',
      'When you click “Ask the relayer” under Find your Safes, it gets your Winterlock signer’s address and answers with the Safes it knows for it.',
    ],
    defaultKeeps: [
      'It keeps these records while the service runs, and its backups keep a copy for 14 days; most of its queue can be read by anyone, and what it sends is public on the chain.',
      'It uses your IP address only to limit how often one address may call it, in memory, and doesn’t store it; the web server in front of it keeps no logs.',
      'When the relayer or its node fails on a request, the relayer’s log can hold the request’s URL (which can name a Safe, a signer or a transaction), for about eight weeks. When the relayer itself fails, its operator gets an alert through Telegram, which can include the same URL.',
    ],
    switchable: false,
    defaultOn: true,
    instead: 'It can’t be switched off.',
    chosenAt: { at: 'relayer', label: 'Choose another relayer' },
  },
  {
    id: SAFE_SERVICE_ID,
    name: 'Safe’s Transaction Service',
    gets: 'Gets your Safes’ addresses when the app reads their queues (in the extension every 5 minutes too, for the count on its toolbar icon) and their activity or checks their signers, and a copy of each proposal and confirmation you sign in a Safe that needs more than one signer’s signature.',
    getsOff: 'Off: this browser sends it nothing until you switch it on again.',
    more: [
      'It is run by Safe, at api.safe.global.',
      'The app asks it for a Safe’s pending transactions when it reads the Safe’s queue.',
      'In the extension, while it is on, the app also reads your Safes’ queues here and at the relayer every 5 minutes, also while Winterlock is closed: it asks for each Safe’s transactions from its nonce on, as when it reads the queue, to count those that wait for your signature on its toolbar icon and, if you switch them on under Notifications, to tell you of new ones.',
      'When you open a Safe’s Activity, the app sends it the Safe’s address and reads the Safe’s executed transactions and incoming transfers there, a page at a time.',
      'When you add or join a Safe, and on a Safe’s Signers and threshold screen, the app checks whether a Winterlock signer must sign for the Safe: it sends it the Safe’s address and reads the Safe’s transactions and messages there, to see which of its keys have signed. It asks only when a key has sent no transaction.',
      'For a Safe that needs more than one signer’s signature, it keeps a copy of your proposals and confirmations, with their signatures (the relayer’s queue gets them first), for co-signers who use Safe’s app.',
      'When you click “Ask Safe’s service” under Find your Safes, it is asked which Safes have your Winterlock signer as a signer, so it gets your Winterlock signer’s address even if you sent it no proposal or confirmation.',
      'What it keeps is public.',
    ],
    switchable: true,
    defaultOn: true,
    whenOff: 'co-signers who use Safe’s app don’t see your proposals and confirmations, and you don’t see theirs. A check of a Safe’s signers doesn’t look there for their signatures, and Activity doesn’t show a Safe’s past transactions. In the extension, the toolbar icon counts nothing and no notification comes.',
    // a key tree without relayerFirst (stale.ts), made before the relayer-first rule of 2026-12-10,
    // which extension 0.2.2 was the first to ship
    whenOffBeforeRule:
      'If this browser joined a Safe before 10 December 2026 (Winterlock 0.2.1 or older), it signs nothing for that Safe while the service is off, because some of its signatures from then may be only at Safe’s service.',
  },
  {
    id: 'walletconnect',
    name: 'WalletConnect’s relay',
    gets: 'Gets the messages between this browser and a site you connect with WalletConnect, encrypted so that it can’t read them, while the site is connected.',
    more: [
      'It is relay.walletconnect.org, run by Reown, and is used only when you connect a site with a WalletConnect code.',
      'It learns that this browser is connected to a site, and carries the messages between the two, encrypted end to end, under a random ID.',
      'The app turns WalletConnect’s telemetry and its Verify service off.',
    ],
    switchable: false,
    defaultOn: true,
    instead: 'It has no switch: disconnect the site to stop it.',
  },
  {
    id: SELECTOR_SERVICE_ID,
    name: '4byte.directory',
    gets: 'A public list of function names, where anyone can add one. When a transaction or a site’s request calls a function that nothing coming with the app names, it gets the first two of the four bytes that name the function (its selector).',
    getsOff:
      'Off until you switch it on. It is a public list of function names, where anyone can add one. Switched on, it gets the first two of the four bytes that name a function (its selector) when a transaction or a site’s request calls a function that nothing coming with the app names.',
    more: [
      'A call names its function only by its selector: four bytes made from the function’s name and the types of its values, which the app turns back into the name with a list.',
      'It doesn’t get the whole selector: it answers with the names whose selectors start with those bytes, and the app picks the call’s own.',
      'This browser keeps an answer for 30 days.',
    ],
    switchable: true,
    defaultOn: false,
    whenOff: 'a function that nothing coming with the app names shows only its selector.',
  },
  {
    id: PRICE_SERVICE_ID,
    name: 'DefiLlama’s price API',
    gets: 'Gets a request for the prices of a fixed list of common tokens, the same from everyone, when Home or a token’s page opens on a main network: it sees your IP address and that you use Winterlock, never your addresses or what you hold.',
    getsOff: 'Off: this browser asks it nothing until you switch it on again.',
    more: [
      'It is coins.llama.fi, DefiLlama’s public price API, asked without a key.',
      'Home and a token’s page ask it for the dollar prices of ETH, USDT, USDC, WETH, DAI and WBTC now, their change over 24 hours, their prices each hour over the last 24 hours, and their prices on each of the last 30 days. Each request names the same tokens, whatever your wallet holds and whichever network it is on, and no address.',
      'This browser keeps the prices for 5 minutes, the hourly prices for an hour and the 30 days for 6 hours, and works out your tokens’ values itself. A token outside the list has no price, and a test network’s tokens have none, so it isn’t asked there.',
    ],
    switchable: true,
    defaultOn: true,
    whenOff: 'Home shows your tokens’ amounts without their values in dollars, and the ridge under the balance stays flat.',
  },
  {
    id: ENS_GATEWAYS_ID,
    name: 'ENS gateways for offchain names',
    gets: 'When you type an ENS name kept offchain into Send’s “To”, such as one ending in cb.id or base.eth, the gateway its resolver names gets the name and the network you send on, and sees your IP address.',
    getsOff: 'Off: an ENS name kept offchain isn’t looked up, and no gateway is asked.',
    more: [
      'A name kept offchain (EIP-3668) is looked up through a gateway that its resolver on Ethereum names, often its issuer’s: for names ending in cb.id or base.eth, Coinbase’s, at api.coinbase.com.',
      'The app asks the gateway itself, over https and without cookies, once for each address of the name it needs: the one for your network, then the one for every network, then its Ethereum address.',
      'Ethereum’s node then gets the gateway’s answer, which the name’s resolver checks. Only the names you type are looked up there: the names the app shows for addresses never ask a gateway.',
    ],
    switchable: true,
    defaultOn: true,
    whenOff: 'Send doesn’t take an ENS name kept offchain, such as one ending in cb.id or base.eth: type its address instead.',
  },
]

/** Not a service: what the sites you connect get, listed after the services, as on the privacy page. */
export const CONNECTED_SITES: OutsideService = {
  id: 'sites',
  name: 'Sites you connect',
  gets: 'Each site gets the address of the Safe you choose for it and the chain, the signatures you approve, and for each transaction you approve its hash or an ID to follow it by.',
  more: ['In the extension, every https site can see that a wallet named Winterlock is installed, as with other wallets (EIP-6963), but learns no address until you connect it.'],
  switchable: false,
  defaultOn: true,
  instead: 'You disconnect a site under Connected sites, in the menu.',
}

const key = (id: string) => `service:${id}`

export function serviceById(id: string): OutsideService {
  const s = SERVICES.find((x) => x.id === id)
  if (!s) throw new Error(`no outside service ${id} is named in the list (services.ts)`)
  return s
}

/** Whether this browser may talk to the service: always for one that can't be switched off. */
export async function serviceOn(db: IDBDatabase, id: string): Promise<boolean> {
  const s = serviceById(id)
  if (!s.switchable) return true
  return (await setting<boolean>(db, key(id))) ?? s.defaultOn
}

export async function setServiceOn(db: IDBDatabase, id: string, on: boolean): Promise<void> {
  if (!serviceById(id).switchable) throw new Error('This service can’t be switched off here.')
  await putSetting(db, key(id), on)
}

/** A request to a service the member switched off: refused before anything leaves the browser. */
export class ServiceOff extends Error {
  constructor(readonly id: string) {
    super(`${serviceById(id).name} is switched off in Settings (Outside services): this browser didn’t ask it.`)
  }
}

/** Throws `ServiceOff` unless the service is on. */
export async function needService(db: IDBDatabase, id: string): Promise<void> {
  if (!(await serviceOn(db, id))) throw new ServiceOff(id)
}
