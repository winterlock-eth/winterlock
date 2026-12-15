# Winterlock release documentation

Start with [how a Winterlock signer works](overview.md). The [mainnet release checklist](production.md) tracks the evidence for Ethereum, OP Mainnet and Arbitrum One. The [deployment guide](../contracts/FLAT-DEPLOYMENT.md) explains how to reproduce the contracts and check them against the [manifest](../contracts/flat-owner.json).

| Question | Read |
| --- | --- |
| What does a Safe owner control? | [Architecture](overview.md) and [credential rights](../formal/flat-owner/FREEZE.md) |
| What should I build and compare? | [Candidate inputs](../contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate) and [implementation proofs](../formal/flat-owner/implementation/README.md) |
| How can I test a complete flow? | [Offline rehearsal](../contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) and [wallet integration tests](../app/README.md#flat-owner-on-local-anvil) |
| What is proved and what still depends on assumptions? | [Release evidence](flat-release-evidence.md) and [signing history requirements](../formal/flat-owner/SIGNING.md) |
| What remains before public use? | [Production checklist](production.md) and [release tracker #168](https://github.com/winterlock-eth/winterlock/issues/168) |

## Writing about Winterlock

Use Ethereum mainnet as the default setting for product explanations, design examples, internal briefs and public communications. Write one version for the website. Review the same build that will be pinned.

Lead with what changes for the person using a Safe. For example, “Your new laptop generates a fresh key. Your family Safe keeps the same owners and threshold.” Explain how the manager authorizes that change before naming a verifier or a contract.

Keep build instructions in the engineering guides. State release availability at the point of installation and audit scope with the evidence. A deployment claim needs a verified address and a network. Show the actual chain when someone signs, receives funds or runs a test. Keep historical results tied to the revision and network that produced them.

## Earlier releases

[Design decisions](decisions.md), [prior findings](findings.md), [the gas comparison](gas/README.md)
and [extension test results](extension-coverage.md) describe their original revisions.
The [December 12 launch review](https://github.com/winterlock-eth/winterlock/blob/5c3d8d3aa21ece16e911000be6109b2fa0f26a08/docs/launch-readiness.md)
concerned an earlier extension. Its addresses, setup instructions and gas estimates
do not establish deployment readiness for this candidate.
