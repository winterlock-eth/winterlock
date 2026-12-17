// The play page's looks for the account menu over the screen (Max, 17 Dec: "it doesn't look like it
// is 'over' something"; screens/switcher.tsx, MENU_LOOKS; design/components.css, 27), to remove with
// the looks not chosen: the menu open on the team Safe's Activity, under the account the back
// control and "Activity", today's look and A, B and C; then A, B and C on its Home. Each from the
// sample's password and records: your wallet, the team Safe chosen, "Treasury"; the team Safe's
// history and its two transfers waiting.

import { renameSafe } from '../lib/account-menu'
import { putSetting } from '../lib/db'
import { addSafe } from '../lib/safe-list'
import { MENU_LOOK_KEY, type MenuLook } from '../screens/switcher'
import type { State } from './states'
import { ALL_SIGN_SAFE, CHAIN, SAFE, type World, book, history, password, safes, sampleAccount, settings, waiting } from './world'

/** The sample's records, "Treasury" beside the team Safe, its history, and the menu's look, or
 * today's where `look` is null. */
const accounts = (look: MenuLook | null) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
  await waiting(w)
  await book(db)
  await addSafe(db, CHAIN, ALL_SIGN_SAFE)
  await renameSafe(db, CHAIN, ALL_SIGN_SAFE, 'Treasury')
  history(w)
  if (look) await putSetting(db, MENU_LOOK_KEY, look)
}

/** Opens the account menu, once the screen's first row (`row`) and the switcher show. */
const opened = (row: string) => async () => {
  for (let i = 0; i < 300 && !(document.querySelector(row) && document.querySelector('[data-testid="safe-switch"]')); i++) await new Promise((r) => setTimeout(r, 50))
  document.querySelector<HTMLElement>('[data-testid="safe-switch"]')?.click()
}

const activity = `/safe/${CHAIN}/${SAFE}/activity`
const onActivity = opened('[data-testid="activity-row"]')
const onHome = opened('[data-testid="token-row"]')

export const MENU_LOOK_STATES: State[] = [
  {
    id: 'menu-open-now',
    label: 'The account menu open on Activity, as it is (after the fix): it hangs from the account’s row, over the back control and “Activity”, the night with its grain inside the field’s edge',
    route: activity,
    seed: accounts(null),
    then: onActivity,
  },
  {
    id: 'menu-open-a',
    label: 'The account menu over Activity, A, raised: the menu on a lighter night, its muted words and rules a step lighter, its flat shade under it, 8 px of a deeper night; the screen under it as it was (setting menu:look a)',
    route: activity,
    seed: accounts('a'),
    then: onActivity,
  },
  {
    id: 'menu-open-b',
    label: 'The account menu over Activity, B, the screen dimmed: everything under the account’s row, the back control, “Activity” and the history, under a scrim of a deeper night; the menu as it is; a tap on the scrim closes the menu and reaches nothing under it (setting menu:look b)',
    route: activity,
    seed: accounts('b'),
    then: onActivity,
  },
  {
    id: 'menu-open-c',
    label: 'The account menu over Activity, C, one sheet with the account: the account’s row and the menu on the lighter night, one edge round both, no rule between them; the menu unfolds from the row in 180 ms, at once with reduced motion (setting menu:look c)',
    route: activity,
    seed: accounts('c'),
    then: onActivity,
  },
  { id: 'menu-open-home-a', label: 'The account menu over the team Safe’s Home, A, raised (setting menu:look a)', route: '/', seed: accounts('a'), then: onHome },
  { id: 'menu-open-home-b', label: 'The account menu over the team Safe’s Home, B, the screen dimmed; a tap on the scrim closes the menu (setting menu:look b)', route: '/', seed: accounts('b'), then: onHome },
  { id: 'menu-open-home-c', label: 'The account menu over the team Safe’s Home, C, one sheet with the account (setting menu:look c)', route: '/', seed: accounts('c'), then: onHome },
]
