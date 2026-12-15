# The Chrome Web Store listing

What the Chrome Web Store's developer dashboard asks for, field by field, to paste in. The upload
is `winterlock-extension-<version>-store.zip` from `npm run extension:zip` (`../README.md`, "Updating the warning list and building
by hand"): the same build as the download, with the files at the zip's root and the manifest
without its `key`. The store gives the item an ID of its own, so a browser that ran the download
sets up again in the store's copy, with a new browser key paired by the admin key.

These notes cover the standard Sepolia review build without WalletConnect. Check the networks
and services in the actual upload before publishing. Replace the Sepolia sentence and reviewer
funding steps only when the production package and relayer are ready.

## Package

- **Upload:** `release-extension/winterlock-extension-<version>-store.zip`.
- **Name and summary** come from the manifest: "Winterlock", and its `description` (at most 132
  characters).

## Store listing

**Description**

> Winterlock brings hash-based signing to Safe wallets in Chrome’s side panel. Hash-based signatures are designed to resist attacks from quantum computers.
>
> Create a wallet or join an existing Safe. Review balances, send ETH and tokens, and check the amount, recipient and relayer fee before signing. Connect to websites that discover wallets through EIP-6963. Review each request in the side panel.
>
> Your Winterlock signer is a contract that acts as an owner of your Safe. Each paired browser has its own signing key. An admin key controls which devices can sign. You can keep it in the browser or use an offline Android phone with QR codes.
>
> This build uses Sepolia. Removing the extension deletes its local keys. Keep your backup before changing browsers or installations.
>
> Source code https://github.com/winterlock-eth/winterlock

- **Category:** the dashboard's list; "Tools" fits best if it is there.
- **Language:** English.
- **Graphic assets** (`images/`, from `../../scripts/store-images.mjs`):
  - Store icon: the package's `icons/icon-128.png`.
  - Screenshots, 1280×800, in this order: `screenshot-1-home.png`, `screenshot-2-quote.png`,
    `screenshot-3-switcher.png`, `screenshot-4-owner.png`, `screenshot-5-welcome.png`.
  - Small promo tile, 440×280: `promo-small-440x280.png`.
  - Marquee (1400×560): optional, none.
- **Official URL / homepage:** https://winterlock.eth.limo/extension/
- **Support URL:** https://github.com/winterlock-eth/winterlock/issues

## Privacy practices

**Single purpose**

> Winterlock lets users manage their Safe wallets, review and sign transactions, and connect to websites using their Winterlock signer.

**Permission justifications**

- `sidePanel`:
  > The wallet's screens live in Chrome's side panel, so they stay open while the user moves between tabs. The toolbar button opens the panel, and a website's request opens it when it is closed.
- Host permissions (content scripts on `https://*/*`, `http://localhost/*`, `http://127.0.0.1/*`):
  > Websites find a wallet through an EIP-6963 announcement and talk to it through an EIP-1193 provider. Two content scripts, in the top frame only, put that provider in the page and carry the site's requests to the side panel. They don't read the page's content. Nothing happens for a site until the user connects it in the side panel, and every transaction or signature it asks for waits for the user's approval there. localhost and 127.0.0.1 are for developers testing their own sites.

- `storage`:
  > The wallet's keys are encrypted with the user's password. Once the user unlocks them, the decryption key is kept in storage.session (held in memory, not written to disk by the browser, not available to content scripts) until the wallet locks itself after a time without use or the browser closes, so the side panel can be closed and opened again without the password. Besides it, only the time of the user's last input is kept there.
- `alarms`:
  > The wallet locks itself after a time without use. While the side panel is closed no page of the extension runs, so an alarm wakes the extension's background script when the lock is due, and it removes the decryption key from storage.session. A second alarm, every 5 minutes while the user has Safe's Transaction Service switched on in Settings and has added an account, wakes it to read the accounts' pending transactions from the relayer's queue and Safe's Transaction Service and show on the toolbar icon how many wait for the user's signature.
- `notifications` (optional, not granted at install):
  > Asked for only when the user turns on "Tell me when a transaction waits for me" in Settings, and given back when they turn it off. The background script then shows one notification for each new transaction that waits for the user's signature, naming the account; what the transaction does is shown only while the wallet is unlocked.
- `favicon`:
  > The side panel names the website in the active tab, so the user sees which site they are about to connect or are connected to. Beside the site's name it shows that site's icon from Chrome's own favicon cache, through the extension's _favicon URL. Nothing is fetched from the site, and the icon is never shown without the site's name.
- `unlimitedStorage`:
  > The wallet's keys are kept in the extension's IndexedDB, as are the user's Safe accounts (addresses and names) whose pending transactions the background script counts on the toolbar icon, and what it last found. Without this permission Chrome may evict that storage under storage pressure, which would delete the user's keys.

**Remote code:** No.

> All code, including the WebAssembly, is in the package. The content security policy's 'wasm-unsafe-eval' lets that bundled WebAssembly run; nothing is fetched and run.

**Data usage**

What the extension sends, and to whom, is on the privacy page. The keys never leave the browser.

- **Financial and payment information:** yes. The Safe transactions the user approves, with their signatures, go to the relayer, which sends them, and for a Safe with more than one owner to Safe's Transaction Service.
- **Website content, web history, user activity:** no. The list of connected sites stays in the browser.
- **Authentication information:** no. Keys stay in the browser; signatures of transactions are the payment data above.
- **Personally identifiable information:** your choice. Nothing the extension sends is a name, email or postal address. The services it calls see the user's IP address, and Safe and owner addresses are pseudonymous.
- The three certifications all hold: no selling or transfer to third parties outside the approved uses, no use or transfer unrelated to the single purpose, no use for creditworthiness or lending.

**Privacy policy URL:** https://winterlock.eth.limo/extension/privacy/ (the page is `extension/privacy/index.html` at the repository's root; it is live once the site is published with it).

## Test instructions (for the reviewer)

> Use a fresh browser profile for this Sepolia build. The relayer offers test USDC for a new wallet while its supply lasts. Use only a new backup created for this review.
>
> 1. Click Winterlock’s toolbar button. In the side panel, choose **Create a new wallet**.
> 2. Enter a new password twice and select **Set the password**.
> 3. Write down the 12 words privately. Select **I wrote them down**, choose the correct word for each of the three positions, then select **Check**.
> 4. Review the signer address and select **Continue**. The browser pairs automatically.
> 5. On the wallet screen, select **Create it now**. Wait for the Sepolia USDC balance to appear. If the relayer offers no grant, stop here.
> 6. Select **Send** and check that USDC is selected. Enter a Sepolia recipient you control and 0.5 USDC. Select **Review**, check the amount, address and fee, then select **Sign and send**. Verify that the transaction executed and the recipient received 0.5 USDC.
> 7. Optionally, open a Sepolia site that lists installed wallets through EIP-6963. Choose **Winterlock** and review the connection request in the side panel.

## Before submitting

- Check that the privacy page is live and matches the services in the submitted build.
- The publisher details in the developer account are the account holder's choice: the account
  asks whether you trade under EU law, and a trader's contact details are shown on the listing.
- Visibility: Public, Unlisted (anyone with the link) or Private (named testers). Every update
  goes through review again.
