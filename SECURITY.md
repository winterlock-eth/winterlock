# Security

Please report vulnerabilities in Winterlock’s signer contracts, browser extension and Android app, including earlier releases. See the [verification record](docs/flat-release-evidence.md) for the scope of the proofs and the [production checklist](docs/production.md) for audit status.

## Reporting a vulnerability

Report it privately through GitHub: **[Report a vulnerability](https://github.com/winterlock-eth/winterlock/security/advisories/new)** (also under the repository's Security tab). Only you and the maintainers see the report.

Please don't open a public issue, pull request or forum post about a vulnerability.

A useful report says:
- **what's affected:** file and line at a commit, or a deployed address
- **what an attacker needs,** and what they can then do
- **how to reproduce it.** A test or a proof of concept against a local chain or fork is welcome. Please don't test against other people's Safes or accounts.

## What happens next

- **An acknowledgement within 3 days.**
- **Updates while we assess and fix it,** in the report's private discussion.
- **Coordinated disclosure:** we publish an advisory once a fix is out, or after 90 days, whichever comes first, unless we agree on another date with you.
- **Credit** in the advisory, unless you'd rather stay anonymous.
- **No bug bounty** yet.

## Scope

**In scope:**
- [Contracts](contracts/src/flat/) and deployment tools. Include the member proxy, owner, verifier adapters and their dependencies, registration evidence and transaction guard. For a testnet report include the affected release and chain.
- The [cryptographic construction](docs/decisions.md), including parameters, tweaks, nonce binding, signing domains and ERC-1271 message handling. Reports about vendored verifiers are welcome here too. We will coordinate with their upstream authors.
- **The signers:** the browser extension (`app/`), the board (`hardware/board-signer/`) and the admin phone app (`android/`), and the Python reference that writes the shared test vectors (`signer/`). This covers key derivation, the key logs, device binding, recovery, the handling of Safe transactions and of dapps, and what each shows before it signs.
- **The relayer** (in a repository of its own, private for now): report it here as the rest.
- **The landing page** (`index.html`).

**Especially wanted:**
- a one-time key signing twice for the same Safe nonce
- a signature that verifies for the wrong Safe, chain, nonce or message
- the signer signing something it didn't show or didn't compute itself
- a lost, copied or rolled-back device undoing a restore or reusing a key

The [flat verification record](docs/flat-release-evidence.md) distinguishes proved properties, tests and assumptions. In particular, signature safety depends on the device retaining its complete history of disclosures.

**Out of scope:**
- **Other projects:** Safe's contracts, Transaction Service and app; ZeroDev Kernel; WalletConnect and Reown; bundlers. Please report those to their projects, unless Winterlock's use of them makes things worse.
- **Testnet-only effects,** such as spending test ETH or gas griefing on testnets.
- **Best-practice suggestions with no concrete impact.** These are welcome as ordinary issues instead.
