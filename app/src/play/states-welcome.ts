// The play page's welcome with its side doors back, and the screens built before for its paths
// (Max, 18 Dec: "why did the welcome screen loose the more options and the secondary buttons?"; then
// "Look up these options on former PRs or branches. no need to develop new."). Ported as they were,
// each label naming where it came from; the wallet's own welcome and setup don't change.
//   - the side doors and More options: round 3, branch wallet-screens-3 (ed99eb5f; PR #198), taken
//     out of the wallet by #252 (consolidation/wallet-boot, 15 Dec) — screens/onboarding.tsx, doors;
//   - the intros "I have a wallet" and "I have a Safe" opened before the password: round 3 —
//     screens/side-doors.tsx.
// What each side path ended on in round 3 is elsewhere on the page or retired: "I have a wallet" on
// Receive's "Move your funds in" (move-in); "I have a Safe" on joining it (round 3's join-first,
// retired with AdminOwner; Add a Safe's join- states are today's); More options on pairing the
// phone or the board (retired).
// Then Max's note on Q266 (18 Dec; Q274, Q275, Q276): More options cleaned up, the intros ending on
// creating the wallet here first, and after creating, Home with a panel over it, each path's end
// its own (screens/ready-over.tsx); the wallet has them in every build (Q290, Q298).

import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import type { ReadyAt } from '../screens/ready-over'
import type { State } from './states'
import { CHAIN, WALLET, type World, holds, password, pricedAsMainnet, sampleAccount, settings } from './world'

/** The first element `selector` finds, once there is one. */
async function shown(selector: string): Promise<HTMLElement> {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

/** The welcome at / while the browser has no wallet (play/catalog.tsx): the one with the doors once
 * their paths are in use, so Back from an intro, the screens after More options and Settings lead
 * to it (Max, 18 Dec, on Q289: "when I go back, I always go back
 * to the old screens"); else the local wallet's, as the play page first opens (first-open). */
export const DOORS = { on: false }

/** The welcome with its doors and the screens of their paths: / the welcome with the doors. */
async function doors() {
  DOORS.on = true
}

/** The panel over Home the catalog shows (play/catalog.tsx), until it is closed or Home is left. */
export const READY_OVER: { at: ReadyAt | null } = { at: null }

/** Home of the wallet just made, priced as on mainnet and holding nothing (as home-empty), with the
 * panel over it at `at`. */
const madeNow = (at: ReadyAt) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
  pricedAsMainnet()
  holds(w, WALLET, { eth: 0n, usdc: 0n, weth: 0n })
  READY_OVER.at = at
}

export const WELCOME_STATES: State[] = [
  {
    id: 'welcome-doors',
    label: 'The welcome with its side doors back (round 3, wallet-screens-3 ed99eb5f; out since #252): “Create a new wallet”, then “I have a wallet” and “I have a Safe” side by side, More options closed at the foot over the links',
    route: '/welcome/doors',
    seed: doors,
  },
  {
    id: 'welcome-doors-more',
    label: 'The same, More options open and cleaned up (Max, on Q266; Q274): one question, “Where should your manager key live?”, and two choices, an old phone with Winterlock Signer or the Winterlock board over USB; no tips, no notes, no third line. Opened in place (Q289): the link where it was, the screen scrolled down just enough to show the choices and the links, more room over the links',
    route: '/welcome/doors',
    seed: doors,
    then: async () => {
      const more = await shown('[data-testid="go-setup"]')
      await document.fonts.ready
      more.click()
    },
  },
  { id: 'have-wallet', label: '“I have a wallet” from the welcome: “What do you have?”, Winterlock’s own recovery words, which bring that wallet back, or another wallet, which leads to a new one and moving the funds (Max, Q411)', route: '/setup/start/wallet', seed: doors },
  { id: 'intro-wallet', label: '“Another wallet”: round 3’s intro before the password (wallet-screens-3 ed99eb5f, intro-wallet), the wallet’s picture (V-43, A3 since 18 Dec: your wallet and the new one, its turning mark, linked by Send), its line on the new wallet, then “First, create your Winterlock wallet here.” (Q275) before “Then send your funds into it from your other wallet.” (Q289), and Create wallet at the foot', route: '/setup/start/wallet/other', seed: doors },
  { id: 'intro-safe', label: 'I have a Safe: round 3’s intro before the password (wallet-screens-3 ed99eb5f, intro-safe), your Winterlock signer joining the Safe (V-43, A3 since 18 Dec: the signers’ bands and a place for one more, the chip rising to it) and its two lines, then “First, create your Winterlock wallet here.” and Create wallet at the foot (Q275)', route: '/setup/start/safe', seed: doors },
  // the panel over Home after creating (Q276), each path's end its own
  { id: 'home-ready-creating', label: 'After the password: Home of the new wallet dimmed under the account menu’s scrim, and over it a panel with the small turning mark and “Creating your wallet…”, no button', route: '/', seed: madeNow('creating') },
  { id: 'home-ready-create', label: 'Its end after “Create a new wallet”: “Your wallet is ready.” and Done; Done or Escape closes it, focus back on Home', route: '/', seed: madeNow('create') },
  { id: 'home-ready-wallet', label: 'Its end after “I have a wallet”: “Your wallet is ready. Next, send your coins here from your other wallet.”, Show my address (Receive) and Later', route: '/', seed: madeNow('wallet') },
  { id: 'home-ready-safe', label: 'Its end after “I have a Safe”: “Your wallet is ready. Next, add your Safe to sign for it here.”, Add your Safe (Add a Safe) and Later', route: '/', seed: madeNow('safe') },
  { id: 'home-ready-more', label: 'Its end after More options, the phone or the board (pending Q285): “Your wallet is ready. Your keys stay encrypted in this browser. You can manage lock settings in Security.” and Done', route: '/', seed: madeNow('more') },
]
