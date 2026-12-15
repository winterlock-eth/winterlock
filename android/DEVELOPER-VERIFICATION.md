# Android developer verification for direct APK distribution

Reviewed on 2026-12-12. Review again by 2027-01-15, before every public
release and whenever the rollout or console instructions change.

## Scope and timeline

The project website and GitHub Releases serve the same APK for users to
transfer to a phone. Publishing this way does not require a Google Play listing.
The [Android rollout](https://developer.android.com/developer-verification)
describes the initial September 30, 2026 protections for participating stores
on certified devices running Android 8 or later in Brazil, Indonesia, Singapore
and Thailand. Google describes a wider global rollout for all apps on certified
devices in 2027. See the [current channels and account options](https://developer.android.com/developer-verification/guides).

The first store rollout alone does not establish how a transferred file behaves
on a particular phone. Android 6 is the app's minimum OS version. It says
nothing about a phone's ability to install an APK offline. The
[Android FAQ](https://developer.android.com/developer-verification/guides/faq)
distinguishes ADB and advanced installation of unregistered apps. Neither
counts as a successful ordinary installation in our test matrix.

## Owner and registration

The publisher has selected an organization account. Its authorized representative
is responsible for registration. Identity verification remains unconfirmed.
The release key custodian handles proof of signing authority offline. The release
maintainer records public status and checks the package on real devices.

1. For distribution exclusively outside Play, select **full distribution** in
   [Android Developer Console](https://developer.android.com/developer-verification/guides/android-developer-console).
   If the publisher also distributes through Play, use its existing Play Console
   and check off-Play keys there. Select **Organization**. Confirm the full registered
   name and address against the legal records. Prepare the organization’s D-U-N-S
   number, verify its website through Google Search Console and gather the
   applicable corporate documents. Follow the [full distribution requirements](https://developer.android.com/developer-verification/guides/full-distribution)
   and complete verification privately in the console.
   A limited invitation-based account does not fit public downloads.
2. On the Packages page check each application ID separately. Compare the
   SHA-256 certificate fingerprint from `apksigner verify --print-certs` on
   the authenticated APK with [release policy](release/policy.json). Keep
   the APK hash and certificate fingerprint distinct.
3. For an existing package follow Google's ownership challenge. The custodian
   reviews the supplied snippet, adds it to the assets of a separate proof build
   and signs that build offline with the existing key. Upload only the requested
   signed proof APK to the console. Keep proof assets out of source control,
   normal builds, CI and public releases. Never upload private keys.
4. Confirm **Registered** and the expected certificate in the console. If
   another key has priority, pause and use the console's review process. Keep
   the installed package name and signing history intact. Record the date,
   public package and outcome here without account details or identity documents.

| Package | Evidence | Registration status |
| --- | --- | --- |
| `eth.winterlock.admin` | Published 0.3.0 certificate SHA-256 `c07ef398868293f9ae523225dc2e4d508ac839952a4a01cb46874ec7f0de4a03` | Private ownership proof and console status pending |
| `eth.winterlock.admin.testnet` | Debug previews only. No public certificate approved. | Assess separately before public distribution. Never register the debug key. |

The future everyday Wallet application is outside this review.

## Installation evidence

Use an expendable certified phone with no existing wallet or real funds. Test
both a clean offline setup and a separately prepared test phone that completed
online setup before going offline. Record the region and store or file manager,
device model, certification, OS and patch level, date, exact APK versions,
connection state, prompts and result. Use normal USB file transfer or removable
media with debugging disabled. Open the verified APK in the file manager and
record whether Android requests permission, connectivity or a developer check.
Revoke temporary installation permission afterwards.

Keep phones with signing state offline. If Android demands connectivity, stop
and record the exact step. Only investigate connected setup on a separate
empty test phone. Follow the [state checks](UPGRADES.md) for a same-certificate
update. A fresh install alone cannot establish update support.

| Test environment | Fresh install | Update | Connectivity and prompts |
| --- | --- | --- | --- |
| Certified Android 8+ device in an initial rollout region | Pending | Pending | Record file manager behaviour independently of store checks |
| Certified recent Android device in a second region | Pending | Pending | Check both setup histories |
| Older supported certified phone, where available | Pending | Pending | Record OS and installer limitations |

Before advertising support, update [the Android status page](site/index.html) with the
specific combinations tested and any limitations. Keep unsupported combinations
explicit. Record ADB emulator results only in the upgrade report.
