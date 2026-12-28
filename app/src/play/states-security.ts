// The play page's states for Security, from the screen bar's menu (screens/security.tsx; design/
// components.css, 54): the list, This browser's lock, auto-lock and password, which act on the play
// page's vault, and the same rows in Settings, then one-time keys and every change to its end, with
// sample data. Each starts from the sample's password, records and team Safe, so the bar's menu and
// its Lock now show.

import { FLOWS } from '../screens/security'
import type { State } from './states'
import { PASSWORD, password, safes, sampleAccount, settings, type World } from './world'

/** The sample's password, records and team Safe. */
async function seed(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
}

/** The first element `selector` finds, once there is one. */
async function shown(selector: string): Promise<HTMLElement> {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

/** Types `value` into the field `selector` finds, as a person's input. */
async function type(selector: string, value: string) {
  const el = (await shown(selector)) as HTMLInputElement
  el.value = value
  el.dispatchEvent(new Event('input', { bubbles: true }))
}

/** The route of a change's step. */
const at = (flow: string, step: string) => `${FLOWS[flow].sample.base}/${flow}/${step}`

/** A state of `flow`'s `step`, its label after the change's name. */
const step = (flow: string, s: string, label: string): State => ({ id: `security-${flow}-${s}`, label: `Security, ${FLOWS[flow].title}: ${label}`, route: at(flow, s), seed })

/** A change's review, progress and end, the same three screens for each. */
const ending = (flow: string, review: string): State[] => [
  step(flow, 'review', `the review, ${review}, each network with its fee, the fee in all “${FLOWS[flow].feePaid ?? 'Paid from your wallet to the relayer'}”, signed with a deadline and sent at once; “${FLOWS[flow].hold}”${FLOWS[flow].danger ? ', danger' : ''}`),
  step(flow, 'sending', 'one transaction per network: Ethereum sent, Arbitrum One and Base done; the end after 5 s'),
  step(flow, 'done', `the end, “${FLOWS[flow].doneTitle}”, every network done${FLOWS[flow].doneNote ? ', and a note' : ''}`),
]

export const SECURITY_STATES: State[] = [
  { id: 'security', label: 'Security, from the bar’s menu: This browser (Lock now, Lock automatically, Change your password), Recovery words (Check my words, Switch to 24 words), Devices (this browser’s payment key, one-time keys: off, move, add, remove), Recovery (Guardian: none; Reset needs a guardian); a 12-word wallet', route: '/security', seed },
  { id: 'security-24', label: 'Security of a 24-word wallet with Anna as guardian: no switch to 24 words; one-time keys running low, 1 payment left on Ethereum; Guardian names Anna; Reset with your guardian opens', route: '/security/24', seed },
  {
    id: 'security-settings',
    label: 'Settings, Password and lock: Security’s This browser rows, Lock now, Lock automatically, Change your password',
    route: '/settings',
    seed,
    then: async () => (await shown('[data-testid="lock-panel"]')).scrollIntoView({ block: 'center' }),
  },
  { id: 'security-settings-lock', label: 'Settings, Lock automatically: the same screen as Security’s, its back control to Settings', route: '/settings/lock', seed },
  { id: 'security-auto-lock', label: 'Security, Lock automatically: the four choices, saved at once (“Saved”)', route: '/security/lock', seed },
  { id: 'security-password', label: 'Security, Change your password: the one in use, the new one twice, Change it', route: '/security/password', seed },
  {
    id: 'security-password-changed',
    label: 'Security, Change your password, done: “Your password is changed.” (the play page’s password is the same again)',
    route: '/security/password',
    seed,
    then: async () => {
      await type('[data-testid="password-current"]', PASSWORD)
      await type('[data-testid="password-next"]', PASSWORD)
      await type('[data-testid="password-next-again"]', PASSWORD)
      ;(await shown('[data-testid="password-change-submit"]:not([disabled])')).click()
      await shown('[data-testid="password-changed"]')
    },
  },
  { id: 'security-check', label: 'Security, Check my words: the 12 words typed into one field, “0 of 12 words” under it, Check them once all 12 are in; nothing is sent', route: '/security/check-words', seed },
  {
    id: 'security-check-typing',
    label: 'Security, Check my words, seven typed: “7 of 12 words”, Check them still off',
    route: '/security/check-words',
    seed,
    then: () => type('[data-testid="word-entry"]', 'basket lunar garden evidence island jacket kitten'),
  },
  { id: 'security-check-match', label: 'Security, Check my words: they match, on Ethereum, Arbitrum One and Base', route: '/security/check-words/match', seed },
  { id: 'security-check-differ', label: 'Security, Check my words: they don’t match; check their order and spelling; Try again', route: '/security/check-words/differ', seed },
  step('words24', 'start', 'what changes, and the note that the 12 words still create the wallet on a network it isn’t on yet'),
  step('words24', 'old', 'type your 12 words to approve the switch, 1 of 4'),
  step('words24', 'new', 'your new 24 words, down each column, under the warning, 2 of 4'),
  step('words24', 'confirm', 'check three of the new words, 3 of 4'),
  ...ending('words24', 'the manager key made from the new 24 words, replacing the 12 words’ key'),
  step('onetime', 'start', 'none set up: what a one-time key is and what it adds, keep them in this browser only; Set up one-time keys'),
  step('onetime', 'words', 'type your 12 words to approve one-time keys'),
  ...ending('onetime', 'one-time keys for the next 2 payments on each network'),
  { id: 'security-onetime-low', label: 'Security, one-time keys running low: 1 payment left on Ethereum, 2 on Arbitrum One and Base; after the last, payments there use the payment key', route: '/security/24/onetime/left', seed },
  { id: 'security-key', label: 'Security, This browser’s payment key: made here, never from your words; what it can and can’t do, its networks, its key type; Move payments to another device', route: '/security/key', seed },
  { id: 'security-devices', label: 'Security, Devices that pay, as the wallet reads them on its network: this browser, another device, and one whose removal isn’t finished', route: '/security/devices', seed },
  { id: 'security-device', label: 'Security, Devices that pay, another device: what it pays from, when it was added, its key type and its check code', route: '/security/devices/1', seed },
  { id: 'security-device-add', label: 'Security, Add a device: the wallet’s code to copy, and the new device’s answer to paste', route: '/security/devices/add', seed },
  { id: 'security-device-review', label: 'Security, Add a device: the eight words to compare, what it adds, on which network; Hold to add', route: '/security/devices/review', seed },
  { id: 'security-device-added', label: 'Security, Add a device: it can pay now, on the network it names', route: '/security/devices/added', seed },
  { id: 'join-wallet', label: 'Join a wallet, in the new browser: the wallet’s code to paste', route: '/security/devices/join', seed },
  { id: 'join-wallet-answer', label: 'Join a wallet: the wallet’s address and this browser’s eight words to compare, its answer to copy, waiting for the wallet', route: '/security/devices/answer', seed },
  { id: 'join-wallet-stale', label: 'Join a wallet: the code is out of date, another is needed', route: '/security/devices/stale', seed },
  { id: 'key-gone', label: 'A browser whose key was removed from its wallet: it can’t pay, the funds are unchanged; Join again', route: '/security/devices/gone', seed },
  { id: 'security-device-half', label: 'Security, Devices that pay, a device whose removal isn’t finished: Finish removing it', route: '/security/devices/2', seed },
  { id: 'security-device-remove', label: 'Security, Devices that pay, removing one: its keys, the network, its check code; the relayer pays; Hold to remove', route: '/security/devices/1/remove', seed },
  { id: 'security-device-removed', label: 'Security, Devices that pay: the device is removed, on the network it names', route: '/security/devices/1/removed', seed },
  step('add', 'pair', 'the code the new device scans (“Join a wallet”), waiting for it; its answer after 5 s, 1 of 4'),
  step('add', 'device', 'the new device’s answer, MacBook Air: the code to compare, its payment key, the proof it holds it, 2 of 4'),
  step('add', 'words', 'type your 12 words to approve, 3 of 4'),
  ...ending('add', 'adding MacBook Air’s payment key'),
  step('move', 'pair', 'the code the new device scans, waiting for it, 1 of 4'),
  step('move', 'device', 'the new device’s answer, 2 of 4'),
  step('move', 'words', 'type your 12 words to approve, 3 of 4'),
  ...ending('move', 'adding MacBook Air’s payment key and retiring this browser’s'),
  step('remove', 'pick', 'choose the device: Pixel 8 or Old laptop, each with its networks, 1 of 3'),
  step('remove', 'words', 'type your 12 words to approve, 2 of 3'),
  ...ending('remove', 'Pixel 8’s payment key removed, on its two networks alone'),
  step('guardian', 'start', 'what a guardian is and what a reset does; Add a guardian'),
  step('guardian', 'gkey', 'the guardian’s key, pasted, and their name, 1 of 3'),
  step('guardian', 'words', 'type your 12 words to approve, 2 of 3'),
  ...ending('guardian', 'Anna added as guardian'),
  step('unguard', 'view', 'Anna, her key, networks and when she was added; Reset with Anna, Remove Anna as guardian'),
  step('unguard', 'words', 'type your 24 words to approve'),
  ...ending('unguard', 'Anna removed as guardian'),
  step('reset', 'start', 'what a reset with Anna removes and what takes over; Start'),
  step('reset', 'new', 'your new 24 words, 1 of 4'),
  step('reset', 'confirm', 'check three of them, 2 of 4'),
  step('reset', 'ask', 'the code Anna scans to approve, waiting for her; her approval after 5 s, 3 of 4'),
  ...ending('reset', 'every key removed, the new words’ manager key, a new payment key here, Anna’s approval'),
]
