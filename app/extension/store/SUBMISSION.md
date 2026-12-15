# Checking a disabled extension candidate

**All submission operations are blocked.** The [workflow](../../../.github/workflows/extension-release.yml) rejects `submit-*` before building. The submission tool separately rejects candidates without enabled networks. Never use a disabled package to update an installed wallet.

## Prepare and inspect

1. Start **Extension store release** on **main**, choose **prepare** and enter the version in `app/extension/manifest.json`. This operation uses the reviewed relayer fixture for loopback tests and needs no publisher access.
2. Verify the recorded commit, synchronized versions and tool versions in `build.json`. The job builds three ZIPs, repeats the build from the matching source archive and compares the SHA-256 digests. Both store packages must have identical payloads outside their manifests.
3. Review the [Chromium](README.md) and [Firefox](FIREFOX.md) checks. The workflow loads the exact ZIPs into disposable profiles and verifies that wallet access stays closed. If the digest, release refusal or browser tests fail, discard the candidate and investigate.
4. For a local package check, run `python3 app/scripts/store_release.py /path/to/new-directory --version 0.4.0` from a clean checkout with the pinned tools. Choose a directory that does not exist. With the app dependencies and test browsers installed, run `app/scripts/test-store.sh /path/to/new-directory`.

The **check-chrome**, **check-firefox** and **check-both** operations read store status. They skip the build and require the protected environment. They do not upload packages.

The publisher job runs on a separate GitHub-hosted runner with the protected
[extension-stores environment](https://github.com/winterlock-eth/winterlock/settings/environments/30738331651/edit).
Require a reviewer, allow only the main branch and keep administrator bypass disabled.
The current reviewer can start and approve a run. Inspect the commit and workflow before approval.
Treat run logs and candidate downloads as public. Keep API secrets out of the repo, issues and artifacts.

## One-time setup

### Chrome

1. Use [Google Cloud Shell](https://shell.cloud.google.com/) with a project you administer.
   Upload the reviewed [setup script](../../scripts/setup-chrome-publisher.sh) and run
   `bash setup-chrome-publisher.sh YOUR_PROJECT_ID`. It enables the required APIs and creates a dedicated
   service account, identity pool and provider. It grants the workflow permission to act as the
   service account. It creates no key. The trust rule pins the organization and repository IDs,
   workflow, main ref, manual event, environment and runner type. If provisioning stops midway,
   inspect the resources in that project before continuing. Existing names stop creation.
2. In the [Chrome Web Store Developer Dashboard](https://chrome.google.com/webstore/devconsole),
   link the printed service account email to the existing publisher.
   [Google allows one service account per publisher](https://developer.chrome.com/docs/webstore/service-accounts).
   Its authority covers the publisher's extensions. Check any existing integration before replacing it.
3. In the GitHub environment, add four **environment variables**. Copy the script's
   `CWS_IDENTITY_PROVIDER` and `CWS_SERVICE_ACCOUNT` values. Copy `CWS_PUBLISHER_ID` from the
   publisher account and `CWS_EXTENSION_ID` from the existing Chrome store item. The unpacked
   extension's ID can differ. Confirm that the dashboard is set to the intended private distribution.
4. Run **check-chrome**. The job requests a short-lived read-only token. Chrome's status
   endpoint does not confirm the distribution setting. After a visibility change, Google can require
   [one manual publication](https://developer.chrome.com/docs/webstore/using-api#publish_an_item)
   before API submissions work. Resolve this in the dashboard without making the listing public.

### Firefox

1. In the account that owns the existing add-on, generate
   [AMO API credentials](https://addons.mozilla.org/en-US/developers/addon/api/key/).
   Save the issuer and secret directly as **environment secrets**
   `AMO_JWT_ISSUER` and `AMO_JWT_SECRET`. Each request gets a new short-lived JWT.
2. Verify the **environment variable** `AMO_CHANNEL` is `listed`. Run **check-firefox**.
   The workflow compares the [public Winterlock listing](https://addons.mozilla.org/en-US/firefox/addon/winterlock/)
   (AMO ID `3161425`) with the developer record for `winterlock@citizentech.de`. It stops if the
   listing is hidden, the IDs differ or the latest listed version differs from the public one.

## Before revisiting publication

A future release needs a reviewed deployment, a new review of the workflow and submission tool, and fresh listing material for the actual package. Confirm the intended store item, privacy disclosures, distribution and version before authorizing any write.

Chrome staged review and public Firefox publication have different effects. A Firefox update may reach users after Mozilla approves it. Chrome can release a staged draft when publication is requested again. After any previous submission error or timeout, inspect both dashboards before taking further action. The two stores have independent state.
