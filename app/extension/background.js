// Chromium uses this file as a service worker and Firefox as a background script.
// The toolbar opens the panel or sidebar. In a local wallet exercise, the
// session alarm clears the unlocked key when the panel has closed.
const firefox = !!globalThis.browser?.sidebarAction
const api = firefox ? browser : chrome

// The auto-lock while no page of the extension is open (src/lib/vault.ts): the app asks for an alarm
// named after its database for when the lock is due, and asks again at each input it keeps, which
// replaces the alarm. When it fires, the unlocked key and the input time leave storage.session; an
// open page sees that and locks too. If the key was there, why it locked follows, for the locked
// screen: "idle" and the time (the get is asked for first, so it reads the key before it goes).
const LOCK_ALARM = 'winterlock-lock:'
api.alarms.onAlarm.addListener((alarm) => {
  if (!alarm.name.startsWith(LOCK_ALARM)) return
  const db = alarm.name.slice(LOCK_ALARM.length)
  const s = api.storage.session
  const key = `winterlock-vault:${db}`
  const was = s.get([key])
  return s
    .remove([key, `winterlock-vault-active:${db}`])
    .then(() => was)
    .then((got) => (got?.[key] ? s.set({ [`winterlock-vault-locked:${db}`]: { reason: 'idle', at: Date.now() } }) : undefined))
})

if (firefox) {
  // Firefox opens a sidebar only inside the handler of the member's own action: the toolbar button
  browser.action.onClicked.addListener(() => {
    browser.sidebarAction.toggle()
  })
} else {
  chrome.sidePanel.setPanelBehavior({ openPanelOnActionClick: true }).catch((e) => console.error(e))
}

// A page's request found no app open in its window (content.js): open the side panel there, which
// then answers the page's requests itself (src/lib/dapp-ext.ts). Only a tab's own content script
// asks; Chrome may refuse without the member's gesture, and Firefox always does (its sidebar opens
// only on the member's action), and then the page is told to open it.
api.runtime.onMessage.addListener((m, sender, reply) => {
  if (m?.type !== 'winterlock:open-panel' || !sender.tab) return
  if (firefox) {
    reply({ opened: false, error: 'Firefox opens the sidebar only from Winterlock’s toolbar button' })
    return
  }
  chrome.sidePanel.open({ windowId: sender.tab.windowId }).then(
    () => reply({ opened: true }),
    (e) => reply({ opened: false, error: String(e?.message ?? e) }),
  )
  return true
})
