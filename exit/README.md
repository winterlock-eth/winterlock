# winterlock-exit

Recovery words in, a signed Safe transaction out.

This tool is for the case that Winterlock's relayer and extension are not available. You give it
the recovery words of a Winterlock wallet. It prints one transaction for the wallet's Safe: its
`to` and its `data`. You send that transaction yourself, from any ordinary account, with any
wallet or tool that can send a transaction with data.

The tool sends nothing. It needs no Winterlock server, no relayer, no extension and no phone app.

## Status

- The tool is **unaudited**.
- It is for the **test networks** only: Sepolia, Arbitrum Sepolia and Base Sepolia. It refuses
  every other network.
- The recovery words' payment key has the type leanSPHINCS:160-v1. This key type is
  experimental: tested, not proved. Its upstream design is under audit and may change.

## What it can do

| Command | What the printed transaction does |
| --- | --- |
| `add-owner --owner 0x…` | The Safe adds an owner. The threshold stays. |
| `remove-owner --owner 0x…` | The Safe removes an owner. The threshold goes down only if it must. |
| `swap-owner --new-owner 0x…` | The Safe replaces the Winterlock member with another owner. |
| `pay --to 0x… --value WEI [--data 0x…]` | The Safe sends ETH or makes a call. |
| `register [--safe 0x…]` | The member takes the words' payment key. See "The register command". |

Two commands print no transaction:

| Command | What it does |
| --- | --- |
| `addresses` | Prints the member's address, its own Safe and the public keys of the words. No network. |
| `read --rpc URL (--safe 0x… \| --member 0x…) --out FILE` | Reads a network and writes a state file. No words. |

Run `winterlock-exit help` for all options.

## Build

```sh
cargo build --release -p winterlock-exit
```

The program is `target/release/winterlock-exit`. It needs Rust 1.89 or later. To read a network
it starts the program `curl`, which must be installed.

## The recovery words

The tool reads the words from standard input: one line of 12 or 24 words.

- On a terminal it asks for them. They are not shown while you type.
- The words are never a command-line argument. The tool refuses arguments that are not options.
- The tool never prints the words and never writes them to a file.
- If you stop the tool while it asks, the terminal may stay without echo. Type `stty echo` and
  press Enter to get it back.

Do not put the words into a command such as `echo "…" | winterlock-exit …`. The shell keeps
such a line in its history.

## Where the network comes in

The tool itself opens no network connection. There are two ways to give it the state of a Safe.

- `--rpc URL`: the tool starts `curl`, which asks the JSON-RPC endpoint at that URL. The tool
  reads the Safe and the member, signs, and then tests the transaction there (`eth_call` and
  `eth_estimateGas`). It says plainly whether the transaction would pass.
- `--state FILE`: the tool uses a file that the `read` command wrote before. No network is used,
  and nothing is tested. See "Offline in two steps".

A transaction acts on one network only. If the Safe exists on other networks, run the command
again for each of them.

## Example 1: a wallet with one owner

The Safe has one owner, the Winterlock member, and you hold the wallet's first recovery words.
The safe way to give the Safe another owner has three steps.

Step 1. Add the new owner. The Safe then has two owners, and one of them must approve.

```sh
winterlock-exit add-owner --owner 0xNEW_OWNER --rpc https://RPC_URL --out tx.json
```

The tool asks for the words. Then it prints something like this:

```
Network:      Sepolia (chain id 11155111)
Safe:         0x…
Signed by:    the member 0x…, with the key at row 0 of the recovery words' rows
What it does: The Safe adds the owner 0x…. It then has 2 owners, and 1 of them must approve a transaction, as now.
SafeTx hash:  0x…
Safe nonce:   0
Test:         It would pass on the latest block (about 440000 gas).

The transaction to send, from any account:
  to:     0x…
  value:  0
  data:   0x6a761202…
```

Send the transaction: `to` is the Safe, `value` is 0, `data` is the long line. One tool that can
do it is Foundry's `cast`:

```sh
cast send 0xSAFE 0xDATA --rpc-url https://RPC_URL
```

Add the option that tells `cast` which account sends. Any account with a little ETH for gas
will do. The file `tx.json` holds the same transaction as one line:
`{"chainId": 11155111, "to": "0x…", "value": "0", "data": "0x…"}`.

Step 2. Test the new owner. Let the new owner approve and send a small transaction of the Safe
with its own wallet. Go on only when that has worked.

Step 3. Remove the member.

```sh
winterlock-exit remove-owner --owner 0xMEMBER --rpc https://RPC_URL
```

After this transaction the recovery words approve nothing for this Safe.

There is also a way in one step:

```sh
winterlock-exit swap-owner --new-owner 0xNEW_OWNER --rpc https://RPC_URL
```

It replaces the member with the new owner at once. Check the address with great care. If the
address is wrong, or nobody holds its key, the Safe is locked for good. The three steps above
do not have this risk, because you test the new owner first.

## Example 2: a Safe with a second owner

The Safe has two owners and needs both approvals: the Winterlock member and one more owner.
Name the Safe with `--safe`. The tool makes the member's part. The other owner's part comes in
one of three ways.

The other owner is an ordinary account and sends the transaction itself:

```sh
winterlock-exit pay --to 0xRECEIVER --value 1000000000000000 \
  --safe 0xSAFE --sender 0xOTHER_OWNER --rpc https://RPC_URL
```

The transaction then counts only when it is sent from `0xOTHER_OWNER`.

The other owner is an ordinary account and signs the SafeTx hash. First get the hash: run the
command with `--export` and read the line `SafeTx hash`. The other owner signs this hash. Then:

```sh
winterlock-exit pay --to 0xRECEIVER --value 1000000000000000 \
  --safe 0xSAFE --with-signature 0xOTHER_OWNER:0xSIGNATURE --rpc https://RPC_URL
```

The signature has 65 bytes. Any account can send this transaction.

The other owner is a second Winterlock member. Its holder runs the same command with
`--export` and gets one line, `0xMEMBER:0xPART`. You add that line with `--with`:

```sh
# the second member's holder, with their words
winterlock-exit pay --to 0xRECEIVER --value 1000000000000000 --safe 0xSAFE --export --rpc https://RPC_URL > part.txt

# you, with your words
winterlock-exit pay --to 0xRECEIVER --value 1000000000000000 --safe 0xSAFE --with "$(cat part.txt)" --rpc https://RPC_URL
```

Both runs must name the same transaction while the Safe has the same nonce. A member's words
sign for a shared Safe only after their key was registered for it. See "The register command".

## Offline in two steps

The computer that sees the words does not need a network.

Step 1, on a computer with a network. No words are needed.

```sh
winterlock-exit read --rpc https://RPC_URL --safe 0xSAFE --out state.json
```

Step 2, on the computer without a network. Carry `state.json` over.

```sh
winterlock-exit add-owner --owner 0xNEW_OWNER --state state.json --out tx.json
```

Carry `tx.json` back and send its transaction. The tool could not test it, so it says
"Not tested". The transaction uses the Safe's nonce from the state file. If the Safe carried out
another transaction in between, this one fails, and you start again at step 1.

The tool trusts the state file. Use only a file that you wrote with `read` yourself.

## After a change of recovery words

A wallet keeps its member when its recovery words are changed. The member's address still
follows from the first words, not from the new ones. So the tool cannot find the member from
the new words alone. Name the Safe with `--safe`, or the member with `--member`:

```sh
winterlock-exit add-owner --owner 0xNEW_OWNER --safe 0xSAFE --rpc https://RPC_URL
```

Use the newest words. Words that were replaced have no key in the member any more, and the tool
says so.

## The register command

The words sign a Safe's transaction with their payment key. The key must be registered in the
member for that Safe. A wallet that the extension set up has the key for its own Safe. Two cases
need `register`:

- The tool says that the words manage the member but their payment key is not registered.
- The member is an owner of a shared Safe. Then run `register --safe 0xSHARED_SAFE`.

`register` prints a transaction to the member, not to the Safe. It is signed by the words'
first key, which manages the member, and by the payment key itself. It must be in a block
within one hour after the block that the tool read. The tool prints the time. Send it like any
other transaction, then run the command that you wanted.

Only the words that manage the member can register a key. If the row for the own Safe holds
another key, `register --replace` puts the words' key in its place.

The extension does not know a key that this tool registered for a shared Safe. It counts it as
a key that it did not set up.

## The count of signatures

Each key can give a limited number of signatures. The tool keeps count. Before a key signs, the
tool writes a record of what the key signs into a file and reads the file back. The files are in
the folder `winterlock-exit-records` in the current directory, one file for each key. The option
`--records DIR` names another folder.

This count knows only this tool on this computer, in this folder. The extension, a phone,
another computer and another folder each keep their own count, and no count sees the others.
Keep the folder, and use the same folder every time. The tool stops a key at 65,343 records
(payment key) or 20,000 records (first key).

The records hold no words and no keys. They hold 32-byte digests of what was signed.

## Limits

- Unaudited, and for the test networks only.
- The keys are derived as the current extension and phone app derive them. A wallet from an
  older test build, with keys derived in another way, is not found.
- The tool makes two kinds of transaction: `execTransaction` on a Safe and `edit` on a member.
  A Safe transaction is always a plain call. There is no delegatecall and no batch.
- The Safe pays no fee and no refund. The account that sends the transaction pays the gas.
- The Safe must have version 1.4.1 or later.
- The tool trusts what the endpoint or the state file says about the Safe: its owners, its
  threshold and its nonce. Wrong data gives a transaction that fails. A nonce that is too high
  gives a transaction that can be carried out later, when the Safe reaches that nonce. What the
  keys sign is always the network, the Safe and the transaction that the tool shows.
- The tool does not check an ECDSA signature given with `--with-signature`. The test on the
  network does, and the Safe does.
- The test shows what would happen on the latest block. The chain can change before you send.
- The tool clears the words and the secrets derived from them after use, as far as the core
  library's types allow. It cannot promise that no copy stays in the computer's memory.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Done. |
| 1 | Refused. The reason is on standard error. Nothing was printed to send. |
| 2 | The command line is wrong. |
| 3 | The transaction was printed, but the test says that it would fail. No file is written for `--out`. |

## Tests

```sh
cargo test -p winterlock-exit   # the crate's own tests
exit/check.sh                   # from end to end on a local chain
```

`check.sh` needs what the app's tests need: see the head of the script. It builds the tool a
second time with the feature `local-chains`, which accepts anvil's chain ids. A normal build
refuses them.
