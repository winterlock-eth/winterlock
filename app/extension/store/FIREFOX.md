# Firefox package verification

**Publication is disabled.** Keep the package and reviewer source ZIP together for local testing. Do not upload either archive to AMO or install this build over an existing wallet.

The desktop test package uses the add-on ID `winterlock@citizentech.de`, a sidebar, a background script and a minimum Firefox version of 140. The Chromium manifest key, side panel and version name are absent. The disabled package declares no data collection. Recheck that declaration and all permissions before enabling any wallet behavior.

[Preparation](SUBMISSION.md) compares the Chromium and Firefox payloads outside their manifests and checks a rebuild from the archived source. The automation reads the section below verbatim.

**Reviewer notes**

  > This is a disabled test package. The sidebar must show that wallet access is unavailable and public networks are disabled. There are no account setup or funding steps.
  >
  > To reproduce the package, extract the matching source ZIP with unzip on Linux so executable bits are restored. Use Node 24.14.0, npm 11.9.0, Rust 1.98.1 with the wasm32-unknown-unknown target and wasm-bindgen-cli 0.2.130. Check those versions against build.json.
  >
  > In the extracted app directory, with no network overrides, local wallet flags, credentials or custom build paths in the environment, run these commands.
  >
  >     npm ci --no-audit --no-fund --prefer-offline
  >     npm run extension:zip
  >     sha256sum release-extension/*-firefox.zip
  >
  > Compare the digest with the Firefox ZIP entry in SHA256SUMS. Use a disposable desktop profile to check the package. The toolbar opens the sidebar. No wallet provider should appear on a test page.
