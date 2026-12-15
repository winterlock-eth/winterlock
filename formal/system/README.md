# One-time signing under profile copies and rollback

Can checking the relayer, Safe Transaction Service and executed transactions
prevent a restored browser from releasing a second digest under the same key?
[The search](RESULTS.md) finds a conflicting pair in six steps if a request
can be read in transit and then refused or lost. Copying a profile gives a
five-step trace. No false RPC nonce or second on-chain execution is needed.

[Tx.lean](SysModel/Tx.lean) models two nonces, two candidate transactions per
nonce and two keys per nonce. The attacker sees requests in transit unless
`wire` is disabled. A stale-log check only sees retained or executed requests.
The search checks conflicting **disclosures**. It does not derive a forged
signature or model a particular verifier, transport or browser storage engine.

[Machine.lean](SysModel/Machine.lean) proves that each successful key choice
has a corresponding run of the [device](../device/README.md) with the matching
undamaged log. This is a local correspondence. The [single-store proof](../keylog/README.md)
relies on exclusive access and durable history. Never restore one-time signing
state from a backup. See [recovery](../recovery/README.md) for the separate
question of making progress after a nonce conflict.

## Reproduce

From this directory run

```sh
lake build search SysModel
lake env lean test/axioms.lean
python3 results.py --check
```

The check replays all eight [scenarios](SysModel/Main.lean) to depth seven
and compares state counts and traces. Run `python3 results.py` to regenerate
the report after reviewing a model change. For a deeper run, use
`lake exe search ot-copy 12 10000000`. The two bounds specify depth and a
state budget checked between layers. [Earlier deep runs](https://github.com/winterlock-eth/winterlock/blob/5c3d8d3aa21ece16e911000be6109b2fa0f26a08/formal/system/RESULTS.md)
use the same transaction model and search algorithm. Some finish before depth
twelve. A search can miss states because of its bounds and 62-bit fingerprints.
Absence of a trace is not a safety proof.
