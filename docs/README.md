# Winterlock release documentation

**Start with the [local deployment rehearsal](../contracts/FLAT-DEPLOYMENT.md).**
Use disposable keys and fresh test accounts. The [candidate manifest](../contracts/flat-owner.json)
is for local checks. Public deployment, including Sepolia, remains disabled.
The first release is planned to be unaudited.

| Question | Read |
| --- | --- |
| What does a Safe owner control? | [Architecture](overview.md) and [credential rights](../formal/flat-owner/FREEZE.md) |
| What should I build and compare? | [Candidate inputs](../contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate) and [implementation proofs](../formal/flat-owner/implementation/README.md) |
| How can I test a complete flow? | [Offline rehearsal](../contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) and [local wallet](../app/README.md#flat-owner-on-local-anvil) |
| What is proved and what still depends on assumptions? | [Release evidence](flat-release-evidence.md) and [signing history requirements](../formal/flat-owner/SIGNING.md) |
| What remains before public use? | [Production checklist](production.md) and [release tracker #168](https://github.com/winterlock-eth/winterlock/issues/168) |

## Earlier releases

[Design decisions](decisions.md), [prior findings](findings.md), [the gas comparison](gas/README.md)
and [extension test results](extension-coverage.md) describe their original revisions.
The [December 12 launch review](https://github.com/winterlock-eth/winterlock/blob/5c3d8d3aa21ece16e911000be6109b2fa0f26a08/docs/launch-readiness.md)
concerned an earlier extension. Its addresses, setup instructions and gas estimates
do not establish deployment readiness for this candidate.
