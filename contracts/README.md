# Winterlock contracts

A Safe lists a Winterlock signer as one owner. The signer checks which keys may approve a payment, change devices or switch signature schemes. Use the [deployment guide](FLAT-DEPLOYMENT.md#reproduce-the-candidate) to reproduce the code and the [release checklist](../docs/production.md) to verify it for each chain.

| Task | Starting point |
| --- | --- |
| Reproduce the candidate | [Build and compare](FLAT-DEPLOYMENT.md#reproduce-the-candidate) against the [single manifest](flat-owner.json) |
| Check deployment, retries, profile changes and retirement | [Run the offline matrix](FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) |
| Inspect an isolated fork | [Read-only preflight](FLAT-DEPLOYMENT.md#check-the-candidate-on-an-isolated-fork) |
| Review the evidence and open decisions | [Verification record](../docs/flat-release-evidence.md), [release checklist](../docs/production.md) and [#168](https://github.com/winterlock-eth/winterlock/issues/168) |

A Safe lists a [FlatMember](src/flat/FlatMember.sol) as its owner.
The member holds the credential table and delegates to [FlatSafeOwner](src/flat/FlatSafeOwner.sol).
[Profiles](src/flat/Profiles.sol) bind credentials to verifier code.
The [deployment script](script/DeployFlatOwner.s.sol) assembles the shared contracts on local chains and the [staging testnets](FLAT-DEPLOYMENT.md#deploy-on-the-testnets).

The vendored single-key account and its [Safe integration test](test/integration/SafeStandardOwner.t.sol)
are a separate interoperability example. They are outside the flat deployment.
