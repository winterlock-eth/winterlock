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
| `add-owner --owner 0x…` | The Safe adds an owner. The transaction sets the threshold to the number that the tool read. |
| `remove-owner --owner 0x…` | The Safe removes an owner. The transaction sets the threshold to the number that the tool read, or to one less if fewer owners are left. |
| `swap-owner --new-owner 0x…` | The Safe replaces the Winterlock member with another owner. |
| `pay --to 0x… --value WEI [--data 0x…]` | The Safe sends ETH or makes a call. |
| `register [--safe 0x…]` | The member takes the words' payment key. See "The register command". |

Two commands print no transaction:

| Command | What it does |
| --- | --- |
| `addresses` | Prints the member's address, its own Safe and the public keys of the words. No network. |
| `read --rpc URL (--safe 0x… \| --member 0x…) --out FILE` | Reads a network and writes a state file. No words. |

Before it signs, every command of the first table shows its plan and asks. See "The plan and the
question". Run `winterlock-exit help` for all options.

## Build

```sh
cargo build --release -p winterlock-exit
```

The program is `target/release/winterlock-exit`. It needs Rust 1.89 or later. To read a network
it starts the program `curl`, which must be installed.

## The recovery words

The tool reads the words from standard input: 12 or 24 words.

- On a terminal it asks for them. They are not shown while you type. The tool switches the
  terminal's echo off with the program `stty`. Then it checks that the echo is off. If the echo
  is still on, or `stty` is missing, the tool reads no words from the terminal and says so. Then
  install `stty`, or give the words from a file.
- The words may be on one line or on several. From a file or a pipe the tool takes all the text.
  On a terminal it takes the first line and the text that comes within a fifth of a second after
  it. So a pasted text with line breaks is taken whole only if all of it arrives in that time.
- Text that comes later on a terminal is not read as words. The echo is on again by then, so
  the terminal shows that text. Where it goes depends on the run. A run that asks before it
  signs throws away what is waiting when the question comes. After that, the next line is the
  answer to the question, and only `yes` counts. A run without a question leaves the text to
  the shell: the shell may run it as a command, and keeps it in its history. That is every run
  with `--yes`, and the command `addresses`. Words from a file do not have this problem.
- The whole text must be exactly one set of 12 or 24 words. The tool refuses more words and
  fewer, and it never uses the first 12 of more words.
- If you type the words by hand, press Enter only once, at the end.
- The words are never a command-line argument. The tool refuses arguments that are not options.
- The tool never prints the words and never writes them to a file. A refusal names a count or
  the place of a wrong word, never a word.
- If you stop the tool while it asks for the words, the terminal may stay without echo. Type
  `stty sane` and press Enter to put it right.
- For the fifth of a second after Enter, the terminal is also without line mode. In that time
  the keys that stop a program, such as Ctrl-C, are read as text and stop nothing, so they
  cannot leave the terminal in that state. The tool then refuses the text, because it is more
  than the words. A program that is killed from outside in that time can leave the terminal in
  that state. `stty sane` puts that right too.

To give the words from a file:

```sh
winterlock-exit addresses < words.txt
```

Such a file is as secret as the words. Do not put the words into a command such as
`echo "…" | winterlock-exit …`. The shell keeps such a line in its history.

## Where the network comes in

The tool itself opens no network connection. There are two ways to give it the state of a Safe.

- `--rpc URL`: the tool starts `curl`, which asks the JSON-RPC endpoint at that URL. The tool
  reads the Safe and the member and shows its plan. After your yes it signs and prints the
  transaction. Then it tests the transaction at the endpoint (`eth_call` and `eth_estimateGas`)
  and says plainly whether it would pass.
- `--state FILE`: the tool uses a file that the `read` command wrote before. No network is used,
  and nothing is tested. See "Offline in two steps".

With `--rpc`, the endpoint sees the signed transaction. The tool sends it there for the test.
Whoever runs the endpoint can read it and could send it. So from your yes on, someone else may
send the transaction. With `--state` the tool signs without showing the transaction to anyone.

The URL must start with `https://`. The tool takes `http://` only for an endpoint on this
computer: `127.0.0.1`, `localhost` or `[::1]`.

For an endpoint on this computer `curl` uses no proxy. For every other endpoint `curl` uses a
proxy that the environment names, for example in `https_proxy` or `ALL_PROXY`. The requests then
go through that proxy. `curl` follows no redirect.

The tool does not print an endpoint's text as it comes. It shows a message of the endpoint after
`The endpoint said:` and in quotation marks. Every character that is not a plain ASCII letter,
digit or sign becomes `?`. A run of spaces becomes one space. The text is cut after 200
characters. It is one line of text, and on a narrow terminal a long line wraps. So a part of the
endpoint's text can start a row of the screen. Read everything up to the closing quotation mark
as the endpoint's words.

One set of requests has 90 seconds in all. An answer may have 1 MiB, and all answers of one set
4 MiB. Past these limits the tool stops asking.

A transaction acts on one network only. If the Safe exists on other networks, run the command
again for each of them.

## The plan and the question

A command that signs first reads the state and makes its plan. It prints the plan on standard
error. The plan names the network, the Safe and what the transaction does in one sentence. It
also names how many owners must approve after it, the Safe's nonce and the SafeTx hash. For
`register` the plan names the member, the row and the deadline.

Then the tool asks: `Sign this? Type yes and press Enter.` It asks on the terminal and reads the
answer there, also when the words come from a file. Only `yes` goes on. Before that nothing is
signed, and no record of a signature is written.

Only an answer that is typed after the question counts. What was typed before the question came
is thrown away, and the tool says so: nobody had read the plan then. The tool needs `stty` for
this. Without it the tool does not ask, and refuses.

Where there is no terminal, for example in a script, the tool cannot ask. It prints the plan and
refuses. Run the command again with `--yes` when the plan is what you want.

With `--yes` nobody has read the plan of that run. A second run with `--rpc` reads the endpoint
again. It may get another network, another nonce or another threshold than the first run showed,
and it signs for what it gets. Two things help:

- Sign from a state file. Write the state with `read`. Look at the plan of a run with
  `--state FILE` and without `--yes`: where there is no terminal, that run prints its plan and
  stops. Then run the same command with `--state FILE --yes`. The second run makes its plan
  from the same file, so it is the plan that you read.
- For `add-owner` and `remove-owner`, give `--threshold N` as well.

```sh
winterlock-exit read --rpc https://RPC_URL --safe 0xSAFE --out state.json
winterlock-exit add-owner --owner 0xNEW_OWNER --state state.json --threshold 1         # shows the plan
winterlock-exit add-owner --owner 0xNEW_OWNER --state state.json --threshold 1 --yes   # signs it
```

Read the line `After it` with care. `add-owner` and `remove-owner` set the Safe's threshold. The
number comes from what the endpoint or the state file says about the Safe. If that is wrong, the
transaction changes the threshold. The line names the number that the transaction sets, and the
number before it with its source. If you know how many owners must approve now, say so with
`--threshold N`. The tool then refuses when it reads another number, and shows both.

## A signed transaction stays valid

Anyone who has a signed transaction can send it. A Safe's transaction stays valid until the Safe
has carried out a transaction with the same nonce: this one or another. It is not cancelled when
you do not send it.

To cancel it, the Safe must carry out another transaction with that nonce first. One that changes
nothing is a payment of 0 from the Safe to itself:

```sh
winterlock-exit pay --to 0xSAFE --value 0 --safe 0xSAFE --rpc https://RPC_URL
```

Send that transaction. After it the first one can never be carried out. The tool prints this
command, with the Safe's address, under every Safe transaction. It prints it under a part that
`--export` makes too: a part stays valid in the same way.

A registration (`register`) stays valid until its deadline. It also ends when another key is
written to the member's rows of the recovery words, or when the member's manager changes.

## Example 1: a wallet with one owner

The Safe has one owner, the Winterlock member, and you hold the wallet's first recovery words.
The safe way to give the Safe another owner has three steps.

Step 1. Add the new owner. The Safe then has two owners, and one of them must approve.

```sh
winterlock-exit add-owner --owner 0xNEW_OWNER --rpc https://RPC_URL --out tx.json
```

The tool asks for the words. Then it shows its plan and asks:

```
Nothing is signed yet. This is what the tool is about to sign.

Network:      Sepolia (chain id 11155111)
Safe:         0x…
Signed by:    the member 0x…, with the key at row 0 of the recovery words' rows
What it does: The Safe adds the owner 0x….
After it:     1 of 2 owners must approve a transaction. The transaction itself sets this number. Before it: 1 of 1, as the endpoint says.
Safe nonce:   0
SafeTx hash:  0x…
Note:         Once it has signed, the tool sends the signed transaction to the endpoint to test it. …

Sign this? Type yes and press Enter. Anything else stops here, and nothing is signed:
```

After `yes` it prints the lines of the plan again, and then:

```
Signed. The transaction to send, from any account:
  to:     0x…
  value:  0
  data:   0x6a761202…

The same as one line of text, for a page or a tool that takes it so:
{"chainId": 11155111, "to": "0x…", "value": "0", "data": "0x6a761202…"}

Test:         It would pass on the latest block (about 440000 gas).
Valid:        Until the Safe has carried out a transaction with the nonce 0: this one or another. …
Seen by:      The endpoint. The tool sent it the signed transaction for the test, so whoever runs the endpoint could send it.
```

Send the transaction: `to` is the Safe, `value` is 0, `data` is the long line. One tool that can
do it is Foundry's `cast`:

```sh
cast send 0xSAFE 0xDATA --rpc-url https://RPC_URL
```

Add the option that tells `cast` which account sends. Any account with a little ETH for gas
will do. The file `tx.json` holds the same transaction as one line:
`{"chainId": 11155111, "to": "0x…", "value": "0", "data": "0x…"}`.

The tool writes no file over another. If the file of `--out` exists already, the tool refuses at
the start, before it asks for the words. Give another name, or remove the file. The same holds
for the file that `read` writes. So when a run ends with another exit code than 1 or 2, a file
with that name is of that run.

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

The signature has 65 bytes. Any account can send this transaction. There are two ways to sign a
hash, and the Safe tells them apart by the signature's last byte:

- A signature of the hash itself, with nothing put before it. Its last byte is `1b` or `1c` (27
  or 28). Give it as it is. `cast wallet sign --no-hash 0xHASH` makes such a signature.
- A signature made as a signed message (`eth_sign`, `personal_sign` or a wallet's "sign
  message", with the 32 bytes of the hash as the message). The signer puts the message prefix
  before the hash. The last byte is `1b` or `1c` here too, and you must add 4 to it before you
  give the signature: `1b` becomes `1f`, and `1c` becomes `20`.

The tool cannot see which of the two a signature is, and it does not check the signature. With
the wrong last byte the test says that the transaction would fail.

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

The tool trusts the state file. Use only a file that you wrote with `read` yourself. Nobody sees
a transaction that was signed from a state file before you send it.

A state file does not choose the Safe. Without `--safe` the tool signs only for the wallet's own
Safe: the one whose address follows from the words. If the file is about another Safe, name that
Safe with `--safe` in step 2 as well. The tool refuses a file about a Safe that you did not name.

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
first key, which manages the member, and by the payment key itself. The member takes it in a
block until its deadline: one hour after the time of the block that the tool read. The plan
shows the deadline as a date and a time (UTC). Send the transaction like any other, then run the
command that you wanted.

The block's time comes from the endpoint or the state file. The tool compares it with this
computer's clock. It refuses, and shows both times, if the block is more than 15 minutes later
than the clock, or if an endpoint's latest block is more than 15 minutes older. So this
computer's clock must be right.

Only the words that manage the member can register a key. If the row for the own Safe holds
another key, `register --replace` puts the words' key in its place.

The plan names the row and what it holds, as the endpoint or the state file says. The tool
cannot see a row that an endpoint hides. If an endpoint shows a row as empty while it holds a
key, the registration takes that key's place without `--replace`. A registration reaches only
the 32 rows of the recovery words in the member: the row for the own Safe and the rows for shared
Safes. It cannot write the member's manager or the rows of its devices.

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
- The Safe must have version 1.4.0 or later. The tool takes the versions that the member
  contract takes: every version but those that start with `0.`, `1.0.`, `1.1.`, `1.2.` and
  `1.3.`. The wallets that the extension sets up have version 1.4.1.
- As a Safe's version the tool takes three numbers of at most four digits with dots between
  them. After them there may be a tail that starts with `+` or `-`. The tail has at most 12
  characters: letters, digits, `+`, `-` and `.`. If a contract gives another text as its
  version, the tool says that the address does not answer as a Safe.
- The tool trusts what the endpoint or the state file says about the Safe: its owners, its
  threshold and its nonce. Wrong data does not always give a transaction that fails. A false
  threshold makes `add-owner` and `remove-owner` change the Safe's threshold: the plan shows the
  number that the transaction sets, and `--threshold` checks the number that was read. A nonce
  that is too high gives a transaction that can be carried out later, when the Safe reaches that
  nonce. What the keys sign is always the network, the Safe and the transaction that the tool
  shows.
- The tool does not read the Safe's modules or its guard. A module can act for the Safe without
  its owners, and a guard can stop the Safe's transactions. The extension sets up a Safe with
  neither.
- With `--rpc` the endpoint sees the signed transaction and could send it. See "Where the
  network comes in".
- The tool does not check an ECDSA signature given with `--with-signature`. The test on the
  network does, and the Safe does.
- The test shows what would happen on the latest block. The chain can change before you send.
- The tool clears the words and the secrets derived from them after use, as far as the core
  library's types allow. It cannot promise that no copy stays in the computer's memory.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Done. For a command that signs: the transaction was printed, and it passed its test, or there was no test (`--state`, `--export`). |
| 1 | Refused. The reason is on standard error. No signature left the tool: nothing was printed to send, and nothing signed was sent to an endpoint. |
| 2 | The command line is wrong. |
| 3 | A transaction was signed and printed, but the test says that it would fail. No file is written for `--out`. No older file has that name either: the tool refuses a name that is taken. |
| 4 | A transaction was signed and printed, but the test could not be done: the endpoint gave no answer that the tool could use. The file of `--out` is written. |
| 5 | A signature was made, but the transaction could not be printed, or the file of `--out` could not be written. The reason is on standard error. |

With the codes 3 and 4 the endpoint has seen the signed transaction. With the code 5 it has seen
it only if the transaction was printed before.

## Tests

```sh
cargo test -p winterlock-exit   # the crate's own tests
exit/check.sh                   # from end to end on a local chain
```

`cargo test` also runs the built tool on terminals of its own (`tests/terminal.rs` starts
`check/terminal.py`): how it reads the words there and how it asks before it signs. That part
needs `python3`, `bash` and `stty`.

`check.sh` needs what the app's tests need: see the head of the script. It builds the tool a
second time with the feature `local-chains`, which accepts anvil's chain ids. A normal build
refuses them.
