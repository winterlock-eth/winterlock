# Firefox: the addons.mozilla.org listing

The same extension as Chrome's, packed for Firefox from the same build by `npm run extension:zip`:
`winterlock-extension-<version>-firefox.zip`, whose manifest `scripts/manifests.mjs` writes
(`firefoxManifest`):

- **The sidebar** instead of Chrome's side panel: `sidebar_action` with the app's page. The toolbar
  button opens and closes it. Firefox opens a sidebar only on the member's own action, so when a
  site asks while Winterlock is closed, the site is told to open it from the toolbar (Chrome opens
  its panel by itself).
- **A background script** instead of the service worker: the same `background.js`, which tells the
  two browsers apart.
- **Firefox's settings** (`browser_specific_settings.gecko`): the add-on's ID
  `winterlock@citizentech.de`, Firefox 140 or later, and its data collection declaration (below).
- **`storage`:** as in Chrome: `storage.session`, the key the password unlocks, in memory until
  the auto-lock or until Firefox closes. The accounts whose queues the background script reads for
  the toolbar icon's count, and what it last found, are in the add-on's IndexedDB, which content
  scripts can't reach (Firefox opens `storage.local` to them).
- **`alarms`:** as in Chrome: with the sidebar closed, an alarm wakes the background script when the
  auto-lock is due, and it drops that key from `storage.session`; another, every 5 minutes while
  Safe's Transaction Service is on and the add-on holds an account, for the toolbar icon's count of
  what waits for the user's signature.
- **`notifications`**, optional (`optional_permissions`): asked for only when the user turns on
  "Tell me when a transaction waits for me" in Settings (Firefox: "Display notifications to you"),
  given back when they turn it off. A click on a notification opens the sidebar only where Firefox
  allows it, which it may not outside the toolbar button.
- **`unlimitedStorage`:** the keys are in the extension's IndexedDB, which Firefox may evict under
  storage pressure unless the add-on has this permission. Firefox names it at install ("Store
  unlimited amount of client-side data").
- No `key`, `side_panel`, `minimum_chrome_version` or `version_name`, and no `favicon`, a permission
  Firefox doesn't have: the sidebar's site bar takes the site's icon from its tab, which Firefox
  gives as a data: URL to an add-on whose content scripts run on the site.

Not in Firefox: the board as the admin device. Firefox has no Web Serial, and the setup says so.
The phone, by QR codes, works.

To try it: `node scripts/manifests.mjs firefox dist-extension <folder>`, then in Firefox
`about:debugging` → This Firefox → Load Temporary Add-on → the folder's `manifest.json`.
`e2e/extension-firefox.spec.ts` loads it into Playwright's Firefox (`npx --no-install playwright
install firefox`).

## Data collection (Firefox's built-in consent)

Firefox shows the declaration at install (`data_collection_permissions`, Firefox 140 and later).
Mozilla counts as collection any data "transferred, shared, or handled outside the add-on or the
local browser". Personal data needs the user's consent, and an optional type is off until the user
turns it on from the add-on (`permissions.request`).

The extension sends the Safe transactions the user approves, with their signatures, to the
relayer, and for a Safe with more than one owner to Safe's Transaction Service. That is Firefox's
`financialAndPaymentInfo` ("transactions"), and the wallet can't work without it. So the manifest
declares it as required, the only type: the user agrees to it on installing.

```json
"data_collection_permissions": { "required": ["financialAndPaymentInfo"] }
```

Three more uses send data of the same type, each only when the user chooses it:

- **"Ask Safe's service"** under Find your Safes sends Safe's Transaction Service the user's owner
  address, to list the Safes that have it as an owner. The owner address is the account the
  user's Safes are held under, as an account number is a bank account's: `financialAndPaymentInfo`.
  It is sent only on that click, and never while Safe's service is switched off in Settings.
- **"Ask the relayer"** under Find your Safes sends the relayer the same owner address, to list the
  Safes it knows with that owner: the same type, `financialAndPaymentInfo`. It is sent only on that
  click. The relayer has no switch, since the wallet sends its transactions through it; Settings
  can name another.
- **The selector-name lookup** sends 4byte.directory the first two bytes of a function selector,
  when nothing that comes with the extension names a function that a transaction, or a site's
  request for one, calls. Those bytes are part of the transaction the user is shown, so they too
  are `financialAndPaymentInfo` ("transactions"), not the site's content. The lookup is off until
  the user switches it on in Settings.

Firefox's consent is by type, not by use, and the type is required already, so none needs a
declaration of its own; the extension's own switches (Settings, Outside services) are where the
user turns Safe's service and the lookup on or off. The add-on declares no optional type and makes
no `permissions.request` for one. Declaring the lookup as an optional type would mean naming a type
the add-on doesn't require, and then asking for it with `permissions.request({ data_collection: [...] })`
from the click on the lookup's switch, checking it before each lookup, and turning the switch off
when the user takes it back in about:addons.

Nothing about the user's activity on sites (`websiteActivity`, `browsingActivity`) or their
content leaves the browser: the list of connected sites stays in it.

## Listing

- **Name, summary:** from the manifest. Firefox's summary says "sidebar" where Chrome's says "side
  panel".
- **Description, screenshots, support and homepage URLs:** use `README.md`, replacing “Chrome’s side panel”
  with “Firefox’s sidebar” and “side panel” with “sidebar”. Keep the sidebar open during site
  requests. The USB board option requires Chrome.
- **Privacy policy:** https://winterlock.eth.limo/extension/privacy/
- **Firefox for Android:** not supported (no sidebar there); leave Android unticked. The validator
  then still warns that Firefox for Android 140 doesn't know `data_collection_permissions` (it
  came in 142): harmless for a desktop-only add-on, and explained in the notes below.

## Source code for the reviewers

Follow [Mozilla’s source submission instructions](https://extensionworkshop.com/documentation/publish/source-code-submission/).
Upload the matching source ZIP alongside the Firefox package. Record the full commit from the
build in the submission notes. These commands apply to the standard Sepolia review build.

**Reviewer notes**

  > The source ZIP contains the Winterlock repository at the submitted commit. Vite bundles the
  > JavaScript and Rust compiles the WebAssembly. Rebuild on Linux with Node 24.14.0, npm 11.9.0,
  > Rust 1.98.1, the wasm32-unknown-unknown target and wasm-bindgen-cli 0.2.130.
  >
  > From the extracted source directory, run the following in Bash.
  >
  > ```sh
  > rustup target add wasm32-unknown-unknown
  > cargo install wasm-bindgen-cli --version 0.2.130 --locked
  > cd app
  > npm ci
  > RELAYER_URL=https://relayer.offbearin.gs VITE_WALLETCONNECT_PROJECT_ID='' COMPANION_PHONE=0 VIRTUAL_BOARD=0 npm run extension:zip
  > sha256sum release-extension/*-firefox.zip
  > ```
  >
  > Compare the hash with the Firefox submission. This build uses no WalletConnect project ID.
  > Only the Chromium manifest includes the Git revision. A source ZIP omits the Git history.
  >
  > The large file assets/phishdestroy-*.txt is a text file of hosts, one per line, that the add-on reads from its own package: the warning list it checks sites against, a copy of PhishDestroy's list of reported sites (MIT, its license in third-party/phishdestroy-destroylist.txt), committed as app/src/data/phishdestroy.txt.
  >
  > The validator's warnings, explained:
  > - `sidePanel.setPanelBehavior` and `sidePanel.open` (background.js): the same background script serves Chrome; in Firefox it takes the other branch (`browser.sidebarAction`), and those two calls never run.
  > - `innerHTML` (assets/index-*.js): Preact's renderer, which sets it only for an element given `dangerouslySetInnerHTML`; the add-on's code never passes that property (app/src has no such use).
  > - `data_collection_permissions` and Firefox for Android: the add-on is for Firefox on the desktop only (Android has no sidebar), and Android isn't selected.
