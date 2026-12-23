// Where the Check of a Safe or an address (screens/check.tsx) and a Safe's own screen while it is
// added (screens/join.tsx) were opened from, so their back control leads there: the menu's "Exposure
// check" and the account menu's three dots go back to the screen under them, "Add this Safe" on a
// check back to the check, and an address typed or scanned back to its field. In this page's memory:
// after a reload, Home for a check and Add a Safe's first screen for a Safe being added.

const from = { check: '/', join: '/join' }

/** `flow` is opened from `route`, the screen shown now where none is given. */
export function cameFrom(flow: keyof typeof from, route: string = location.hash.replace(/^#/, '') || '/') {
  from[flow] = route
}

/** The route `flow`'s back control leads to. */
export const wayBack = (flow: keyof typeof from): string => from[flow]
