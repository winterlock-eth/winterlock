// Sending from the person's own account in place of a relayer: what the wallet hands out, and how.
// The wallet signs as always and never sends from here. It shows a call to copy (network, `to`,
// `data`; the value is always 0), and where the build names the sending page, a link that opens
// that page with the call: an ordinary web page, as another wallet's extension shows itself to web
// pages only, never to this extension's own. The call goes in the link's fragment, which a browser
// sends to no server. It is always the person's choice, never what the wallet does by itself where
// a relayer fails (flat-relay.ts).
import { type Address, type Hex, getAddress } from 'viem'
import { flatRelayUrl } from './flat-relay'

/** A call for the person's own account: to `to` on `chain`, with no value. */
export interface CallToSend {
  chain: number
  to: Address
  data: Hex
}

/** The call as text, for a tool or the sending page's paste field: chain id, target, value and
 * data. The value is always "0". */
export function callJson(call: CallToSend): string {
  return JSON.stringify({ chainId: call.chain, to: getAddress(call.to), value: '0', data: call.data })
}

/** The sending page this build names (VITE_SEND_PAGE), or none: an https page, or one on this
 * machine in development, with no query or fragment of its own. */
export function sendPage(config: string | undefined = import.meta.env.VITE_SEND_PAGE): string | undefined {
  if (!config) return
  let u: URL
  try {
    u = new URL(config)
  } catch {
    return
  }
  const here = u.protocol === 'http:' && ['127.0.0.1', 'localhost'].includes(u.hostname)
  if ((u.protocol !== 'https:' && !here) || u.username || u.password || u.search || u.hash) return
  return u.href
}

/** The link that opens the sending page `page` with `call`, in the fragment: `c` the chain id, `to`
 * and `data` as hex. */
export function sendPageLink(page: string, call: CallToSend): string {
  return `${page}#c=${call.chain}&to=${getAddress(call.to)}&data=${call.data}`
}

/** Whether this build has a relayer: only then a payment can be one that no relayer sends. A local
 * chain without one sends directly, as it always did. */
export function relayerConfigured(): boolean {
  try {
    return !!flatRelayUrl()
  } catch {
    return false
  }
}

/** Words for sending from the own account. */
export const OWN_TEXTS = {
  title: 'Send it yourself',
  /** the pending screen's head for a payment signed for the own account that is not on the chain */
  waitsTitle: 'Signed, not sent yet',
  waits: (what: string) => `This ${what} waits for you to send it. It executes once an account of your own has sent it: see “Send it yourself” below.`,
  /** a payment signed for the own account */
  signedOwn: (what: string) => `You signed this ${what} for your own account to send. No relayer sends it, and your wallet pays no fee for it. The account that sends it pays the network fee.`,
  /** a payment signed for a relayer */
  signedRelayer: (what: string) => `If the relayer doesn’t send this ${what}, an ordinary account of yours can: the same signed ${what}, with no new signature. The account that sends it pays the network fee.`,
  /** what the Safe still pays, with the amount between */
  stillPays: ['Your wallet still pays the fee it signed, up to', 'to the fee recipient above, whoever sends it.'],
  prepare: 'Prepare it for my account',
  preparing: 'Checking the saved transaction',
  how: (network: string) => `Send this from an account of yours on ${network} to your Safe, with no ETH attached:`,
  to: 'To',
  data: (bytes: number) => `Data · ${bytes} bytes`,
  copyData: 'Copy the data',
  copyAll: 'Copy all as text',
  open: 'Open the sending page',
  after: (nonce: bigint) => `Anyone who has this data can send it until Safe nonce ${nonce} is used. Once it is sent, Check receipt shows the outcome.`,
  /** where the wallet doesn't find what the own account sent */
  sentAlready: 'Sent it already, and Check receipt doesn’t find it? Paste the hash of the transaction your account sent:',
  /** once the nonce is used and the wallet hasn't found the transaction that used it */
  sentUsed: (nonce: bigint) => `Safe nonce ${nonce} is used. If Check receipt doesn’t find the transaction that used it, paste its hash here: the one your account sent, or the one a block explorer shows for your Safe.`,
  hash: 'Transaction hash',
  useHash: 'Check this transaction',
  checkingHash: 'Reading the transaction',
  /** signed for a relayer that this build doesn't name; `cancel`: a cancellation can be offered */
  elsewhere: (what: string, cancel: boolean) => `This ${what} was signed for a relayer that this version of your wallet doesn’t use, so it can’t be sent again from here. You can send it yourself${cancel ? ', or cancel it from your own account' : ''}: see “Send it yourself” below.`,
  cancelOwn: 'No relayer sends the cancellation, and your wallet pays no fee for it: your own account sends it and pays the network fee.',
  cancelInstead: 'Cancel from my own account',
}
