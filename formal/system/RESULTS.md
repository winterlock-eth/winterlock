# One-time signing log search

Model SHA-256 `9529268b8acf3de12df0e2367a952de9a980a60d2b87f02faeb2a2b2ccc4ebf3`.
These bounded searches cover two nonces and two transactions per nonce. An absent witness through seven steps gives no guarantee for longer runs. See the [model and assumptions](README.md).

| Scenario | States | First conflicting disclosure |
| --- | ---: | --- |
| `ot-plain` | 29,255 | None found |
| `ot-rollback` | 88,942 | None found |
| `ot-rollback-refused` | 191,844 | Step 6 |
| `ot-rollback-refused-nowire` | 95,758 | None found |
| `ot-rollback-lost` | 191,844 | Step 6 |
| `ot-rollback-relayer-only` | 87,062 | Step 6 |
| `ot-copy` | 372,124 | Step 5 |
| `ot-rollback-no-check` | 65,926 | Step 6 |

## ot-rollback-refused

```text
1. browser 0's profile is backed up
  2. browser 0 signs transaction 1 (nonce 0) with one-time key 0
  3. browser 0's request with key 0's signature of 1: the relayer refuses it, Safe's service is away
  4. browser 0's profile is restored from the backup
  5. browser 0 signs transaction 2 (nonce 0) with one-time key 0
  6. browser 0's request with key 0's signature of 2: the relayer keeps it
```

## ot-rollback-lost

```text
1. browser 0's profile is backed up
  2. browser 0 signs transaction 1 (nonce 0) with one-time key 0
  3. browser 0's request with key 0's signature of 1: lost on its way
  4. browser 0's profile is restored from the backup
  5. browser 0 signs transaction 2 (nonce 0) with one-time key 0
  6. browser 0's request with key 0's signature of 2: the relayer keeps it
```

## ot-rollback-relayer-only

```text
1. browser 0's profile is backed up
  2. browser 0 signs transaction 1 (nonce 0) with one-time key 0
  3. browser 0's request with key 0's signature of 1: the relayer refuses it, Safe's service is away
  4. browser 0's profile is restored from the backup
  5. browser 0 signs transaction 2 (nonce 0) with one-time key 0
  6. browser 0's request with key 0's signature of 2: the relayer keeps it
```

## ot-copy

```text
1. browser 0's profile is copied to a new browser
  2. browser 0 signs transaction 1 (nonce 0) with one-time key 0
  3. browser 0's request with key 0's signature of 1: the relayer refuses it, Safe's service is away
  4. browser 1 signs transaction 2 (nonce 0) with one-time key 0
  5. browser 1's request with key 0's signature of 2: the relayer keeps it
```

## ot-rollback-no-check

```text
1. browser 0's profile is backed up
  2. browser 0 signs transaction 1 (nonce 0) with one-time key 0
  3. browser 0's request with key 0's signature of 1: the relayer keeps it
  4. browser 0's profile is restored from the backup
  5. browser 0 signs transaction 2 (nonce 0) with one-time key 0
  6. browser 0's request with key 0's signature of 2: the relayer keeps it
```
