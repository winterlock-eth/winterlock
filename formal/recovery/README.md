# When can the Safe advance?

[Recovery.lean](Recovery.lean) extends the [system transaction model](../system/SysModel/Tx.lean)
with a threshold of distinct owner addresses. The result concerns the Safe nonce.
A competing payment winning the race also advances the nonce. The proof gives no
guarantee that a particular payment or cancellation wins.

## Results

| Lean theorem in `SysModel.Reserve` | What it establishes |
| --- | --- |
| `preserved`, `can_cancel`, `pick_cancel` | After any number of permitted writes, an enrolled device covering this nonce can sign the agreed cancellation. The existing picker either retries that hash or records one use and then signs. |
| `necessary` | If the nonce advanced, enough distinct owners could back at least one common hash. A second device for one owner never supplies another owner's vote. |
| `live`, `witness` | With enough prepared owners and fair delivery and execution, every valid run eventually advances past this nonce. For any such quorum, a valid fair run exists in which the agreed cancel commits. |
| `live_until` | The result extends to any finite target if each intervening nonce has its own prepared quorum and fair execution. The owners, threshold, devices and agreed cancellation may change between nonces. |
| `unavailable` | In a 2-of-2 Safe, one available owner cannot form a quorum, even with unlimited signing capacity. |
| `split_cancel`, `split_stuck`, `fair_stall` | Two owners each signed a different payment, then a different cancellation. Neither can sign a third hash. No common hash can reach two votes while these are their only sources. A run that delivers every available signature immediately can stay at this nonce forever. |
| `no_inclusion` | Both signatures can be present at every instant while the nonce stays unchanged forever if no transaction is included. |

## Assumptions

Each snapshot fixes a Safe, chain and nonce. A hash identifies the entire transaction,
including its refund fields. Owners must agree on one hash for the reserve guarantee.
A cancel here means a zero-value CALL to the Safe itself with empty data. Agreement
on that shape alone is insufficient. A device can sign only for its owner. An external
vote can represent an ordinary signer or an existing valid signature.

`History` starts with an empty log. It uses the device's actual Lean decision function
and the successful append that `write_reads` checks. It permits arbitrary writes at other
nonces. At this nonce a fresh second use must match the agreed hash. Retrying, refusing,
or stopping before the durable append leaves the log unchanged. A lost response after
the append still consumes a key. The proof assumes working storage, access to the key
and the agreed transaction, a complete log, and continued valid enrollment. Rollback,
cloned devices, lost keys, and an override that spends the last key on a replacement
are outside this history. A separate available device can witness the same owner's
preparedness if its own history meets the rule.

`Valid` models the ordinary Safe threshold path. A committed transaction has a quorum
and increments the nonce. Waiting, failed submission and reverted execution leave it
unchanged. This abstracts away signature verification, RPCs, contract code, modules
and chain reorganizations. `Fair` requires capable owners to cooperate and eventually
deliver their signatures, approvals to remain available while the nonce is open, and
an executable quorum to lead to inclusion. That last assumption requires a usable
submission route, sufficient gas and funds, and a guard that allows execution. There
is no deadline or bound on retries. Tree renewal is a precondition at a boundary.

The browser and Android enforce a cancellation shape. They cannot force all owners to
agree on refund fields or keep a backup device available. The connection from these
applications to the model is tested. The Lean proof reuses `Device.OneTime.decide`,
`read` and `write_then_sign`, and connects them to `SysModel.Tx.pick`. It imports the
[transaction model](../system/README.md).

## Could the slot key break a deadlock?

The baseline model permits only one-time signatures for Safe transactions.
It does not count SafeMessage signatures toward a SafeTx. These are assumptions
of this scenario, independent of [FlatOwner](../../contracts/src/flat/FlatOwner.sol). The `Hypothetical` namespace explores a future cancellation-only verifier
with a separate signing domain under the active device key. The chain, Safe, owner,
slot and setting are fixed in the example. No change to a verifier is proved or shipped here.

In the split example owner 0 has already signed cancel 3. If owner 1 can use a
stateless signature for that same hash, the two owners can reach threshold.
`Hypothetical.rescued` proves progress with the same fairness assumptions.
`Hypothetical.capacity` uses the real stateless budget decision and read rules.
A free signature or an exact retry of the last digest is sufficient.
`Hypothetical.exhausted` proves the deadlock remains after exhausting the
budget without a matching retry. The extra path cannot supply a missing owner.

## Reproduce

From this directory, run `lake build` and `lake env lean test/axioms.lean`.
The repository's `check-proofs.py proofs` also builds this project and checks each
listed theorem for dependencies beyond Lean's three standard axioms.
