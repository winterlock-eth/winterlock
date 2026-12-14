# Submitting a tested extension

Run **Extension store release** from **main**. Use **prepare** for builds without store access.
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
3. Treat approval of any **public Firefox** operation as permission to publish to users.
   Mozilla can distribute a listed update after approval without a second publisher action.
   To rehearse without submitting, use **prepare** or **check-firefox**. The workflow never
   changes visibility or creates an unlisted version. See [Mozilla's submission API](https://mozilla.github.io/addons-server/topics/api/addons.html).

## Each release

Choose the operation and enter the committed version. Check operations ignore the version and
skip the build. They still require approval to use the environment.

| Operation | Result after approval |
| --- | --- |
| `check-chrome`, `check-firefox`, `check-both` | Read the existing item status. No uploads. |
| `submit-chrome` | Upload to the existing item and request **staged** review. Release later in the dashboard. |
| `submit-public-firefox` | Submit a **public update** with source and reviewer instructions, then add release notes. |
| `submit-chrome-and-public-firefox` | Check both destinations, then request staged Chrome review and a **public Firefox update**. |

Inspect the summary and approve only the intended operation. The job downloads the exact artifact
from the successful test job and checks the commit, version and digests before transmitting bytes.
No scheduled submission, automatic listing changes or automatic Chrome final publication occur.

Do not edit Chrome drafts or submit through another client during a run. Google publishes the
current draft, and calling publish on a staged revision can release it. The job refuses an existing
submission and checks again immediately before requesting staged review. Review the dashboard
before the final click. Firefox can distribute the update once Mozilla approves it.

The two stores cannot commit together. On any failure or timeout, inspect both dashboards before
retrying. Never repeat a successful submission. If Chrome is pending or staged, use
`submit-public-firefox` alone at the same commit when appropriate. If the Firefox notes step failed,
edit the already created version manually. For a changed package, increment the version and rebuild.
