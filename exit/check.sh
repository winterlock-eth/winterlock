#!/usr/bin/env bash
# The exit tool from end to end on a local chain (anvil). The app's own code makes the wallets
# (check/test/wallets.test.ts: the extension's setup, with the keys and the words of the core's
# WebAssembly). The tool gets only a wallet's recovery words and addresses. Each transaction it
# prints is sent from one of anvil's accounts with curl (eth_sendTransaction), and the chain is
# read back. A transaction that the tool says would pass must pass. At the end the app's encoder
# takes every transaction apart and encodes it again (check/test/calldata.test.ts): the same bytes.
#
# With EXIT_CHECK_SAMPLES=FOLDER, the swap-owner and the register transaction of the run are
# copied to FOLDER (check/samples holds those of one run).
#
# Before the chain starts, check/terminal.py runs the released tool on terminals of its own: how it
# reads the words there, and how it asks before it signs.
#
# Needs what the app's tests need: app/node_modules (npm ci), the WebAssembly (npm run wasm), the
# contracts' build (forge build --skip script, in contracts/), Safe's releases (contracts/setup.sh),
# and anvil and cast (Foundry) on the PATH or in ~/.foundry/bin. And python3, for the terminals.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.foundry/bin:$PATH"

fail() {
  echo "FAILED: $*" >&2
  exit 1
}

echo "== the tool: a build for local chains, then the build as released"
tmp="$(mktemp -d)"
anvil_pid=""
trap 'if [ -n "$anvil_pid" ]; then kill "$anvil_pid" 2>/dev/null || true; fi; rm -rf "$tmp"' EXIT
cargo build --locked --quiet --release -p winterlock-exit --features local-chains
cp target/release/winterlock-exit "$tmp/winterlock-exit-local"
# Last, so that target/release holds the tool as released: it refuses a local chain.
cargo build --locked --quiet --release -p winterlock-exit
bin="$tmp/winterlock-exit-local"
released="$PWD/target/release/winterlock-exit"

echo "== the tool on a terminal: the words, and the question before it signs"
python3 exit/check/terminal.py "$released"

echo "== a local chain"
anvil --host 127.0.0.1 --port 0 --chain-id 31337 > "$tmp/anvil.log" 2>&1 &
anvil_pid=$!
url=""
for _ in $(seq 100); do
  url="$(sed -n 's|^Listening on \(127\.0\.0\.1:[0-9]*\)$|http://\1|p' "$tmp/anvil.log")"
  [ -n "$url" ] && break
  sleep 0.1
done
[ -n "$url" ] || fail "anvil did not start"

echo "== seven wallets, made by the app's own code"
(cd app && EXIT_CHECK_RPC="$url" EXIT_CHECK_DIR="$tmp" npx --no-install vitest run --dir ../exit/check wallets)
for w in w1 w2 w3 w4 w5 w6 w7; do
  [ -s "$tmp/$w.words" ] || fail "the wallet $w was not made"
done

# --- helpers ---

# rpc METHOD PARAMS: a JSON-RPC request to the chain.
rpc() {
  printf '{"jsonrpc":"2.0","id":1,"method":"%s","params":%s}' "$1" "$2" |
    curl -s -H 'Content-Type: application/json' -d @- "$url"
}

# field FILE NAME: a field of the file that the tool writes with --out, which is one line:
# {"chainId": 31337, "to": "0x..", "value": "0", "data": "0x.."}
field() {
  sed -n "s/.*\"$2\": \"\\{0,1\\}\\([^\",}]*\\).*/\\1/p" "$1"
}

# send FILE FROM: sends the transaction of FILE from an account of the chain. It must be carried
# out. A copy of the file is kept for the check of the encoding.
sent=0
mkdir "$tmp/sent"
send() {
  local answer hash
  [ "$(field "$1" chainId)" = 31337 ] && [ "$(field "$1" value)" = 0 ] || fail "$1 is not a transaction for this chain"
  sent=$((sent + 1))
  cp "$1" "$tmp/sent/$(printf '%02d' "$sent").json"
  answer="$(rpc eth_sendTransaction "[{\"from\":\"$2\",\"to\":\"$(field "$1" to)\",\"data\":\"$(field "$1" data)\"}]")"
  hash="$(printf '%s' "$answer" | sed -n 's/.*"result":"\(0x[0-9a-f]*\)".*/\1/p')"
  [ -n "$hash" ] || fail "the chain did not take the transaction: $answer"
  rpc eth_getTransactionReceipt "[\"$hash\"]" | grep -q '"status":"0x1"' || fail "the transaction $hash was not carried out"
}

# tool WALLET ARGUMENTS: the tool with the wallet's recovery words on standard input.
tool() {
  local wallet="$1"
  shift
  "$bin" "$@" < "$tmp/$wallet.words"
}

# passes WALLET ARGUMENTS: the tool signs, tests the transaction on the chain and says it would
# pass. The transaction is in tx.json afterwards, and the plan that the tool showed before it
# signed in err.txt. No terminal is here to ask on, so every run that may sign has --yes.
passes() {
  rm -f "$tmp/tx.json"
  tool "$@" --rpc "$url" --records "$tmp/records" --out "$tmp/tx.json" --yes > "$tmp/out.txt" 2> "$tmp/err.txt" ||
    fail "the tool refused: $* ($(cat "$tmp/err.txt"))"
  grep -q "It would pass on the latest block" "$tmp/out.txt" || fail "the tool did not say that it would pass: $*"
}

# refuses TEXT WALLET ARGUMENTS: the tool ends with exit code 1 and TEXT, prints nothing on
# standard output and writes no record.
refuses() {
  local text="$1" code=0 before
  shift
  before="$(records)"
  tool "$@" --rpc "$url" --records "$tmp/records" --yes > "$tmp/out.txt" 2> "$tmp/err.txt" || code=$?
  [ "$code" = 1 ] || fail "exit code $code, not a refusal: $*"
  [ ! -s "$tmp/out.txt" ] || fail "a refusal printed on standard output: $*"
  grep -qF -- "$text" "$tmp/err.txt" || fail "the refusal does not say \"$text\": $(cat "$tmp/err.txt")"
  [ "$(records)" = "$before" ] || fail "a refusal wrote a record: $*"
}

# planned TEXT: the plan that the tool showed before it signed says TEXT.
planned() {
  grep -qF -- "$1" "$tmp/err.txt" || fail "the plan does not say \"$1\": $(cat "$tmp/err.txt")"
}

# sample NAME: keeps the transaction just sent as a sample, if a folder for samples was named.
sample() {
  [ -z "${EXIT_CHECK_SAMPLES:-}" ] || cp "$tmp/tx.json" "$EXIT_CHECK_SAMPLES/$1.json"
}

# The records of all keys: each file with its size.
records() {
  [ -d "$tmp/records" ] || return 0
  find "$tmp/records" -type f -printf '%f %s\n' | sort
}

# same GOT EXPECTED WHAT: equal, whatever the case of the addresses' letters.
same() {
  [ "${1,,}" = "${2,,}" ] || fail "$3: got $1, expected $2"
  echo "   $3: $1"
}

owners() { cast call "$1" "getOwners()(address[])" --rpc-url "$url"; }
threshold() { cast call "$1" "getThreshold()(uint256)" --rpc-url "$url"; }
balance() { cast balance "$1" --rpc-url "$url"; }
fund() { rpc anvil_setBalance "[\"$1\",\"0xde0b6b3a7640000\"]" > /dev/null; }
row() { cast call "$1" "rowAt(uint128)((bytes32,bytes32,address,uint64,uint8,uint8),bytes32,uint64,uint64)" "$2" --rpc-url "$url"; }
words_key() { tool "$1" addresses | sed -n 's/^ *material: *//p'; }

accounts="$(rpc eth_accounts '[]')"
account() { printf '%s' "$accounts" | grep -o '0x[0-9a-fA-F]\{40\}' | sed -n "$1p"; }
A0="$(account 1)"
A1="$(account 2)"
A2="$(account 3)"
for w in 1 2 3 4 5 6 7; do
  declare "m$w=$(cat "$tmp/w$w.member")" "s$w=$(cat "$tmp/w$w.safe")"
done
# Accounts that hold nothing at the start.
R1=0x00000000000000000000000000000000000c0001
R2=0x00000000000000000000000000000000000c0002
R3=0x00000000000000000000000000000000000c0003
R4=0x00000000000000000000000000000000000c0004
R5=0x00000000000000000000000000000000000c0005
R6=0x00000000000000000000000000000000000c0006
CHANGE_THRESHOLD_2="$(cast calldata "changeThreshold(uint256)" 2)"
# The first of the recovery words' rows (3 << 64), and the one after it.
WORDS=55340232221128654848
WORDS_1=55340232221128654849

echo "== the tool derives the member that the extension made, for 12 and for 24 words"
same "$(tool w1 addresses | sed -n 's/^Member: *//p')" "$m1" "member of w1's words"
same "$(tool w6 addresses | sed -n 's/^Member: *//p')" "$m6" "member of w6's words"

echo "== (a) one owner: add an owner, then remove the member"
passes w1 add-owner --owner "$A1" --safe "$s1"
planned "Nothing is signed yet."
planned "1 of 2 owners must approve a transaction. The transaction itself sets this number. Before it: 1 of 1, as the endpoint says."
# The user states how many owners must approve now. A number that the chain does not give is refused.
refuses "--threshold says that 2 of the Safe's owners must approve a transaction now, and the endpoint says 1." w1 add-owner --owner "$A1" --safe "$s1" --threshold 2
send "$tmp/tx.json" "$A0"
same "$(owners "$s1")" "[$A1, $m1]" "owners after add-owner"
same "$(threshold "$s1")" 1 "threshold"
passes w1 remove-owner --owner "$m1" --safe "$s1" --threshold 1
send "$tmp/tx.json" "$A0"
same "$(owners "$s1")" "[$A1]" "owners after remove-owner"
same "$(threshold "$s1")" 1 "threshold"
refuses "No owner of the Safe" w1 pay --to "$R1" --value 1 --safe "$s1"

echo "== (b) one owner: swap-owner"
passes w2 swap-owner --new-owner "$A2" --safe "$s2"
send "$tmp/tx.json" "$A0"
sample swap-owner
same "$(owners "$s2")" "[$A2]" "owners after swap-owner"

echo "== (c) a payment"
fund "$s3"
passes w3 pay --to "$R1" --value 250000000000000000 --safe "$s3"
send "$tmp/tx.json" "$A0"
same "$(balance "$R1")" 250000000000000000 "balance of the receiver"
same "$(balance "$s3")" 750000000000000000 "balance of the Safe"
# More than the Safe holds: the tool says that it would fail, ends with exit code 3, and writes
# no file for --out.
code=0
tool w3 pay --to "$R1" --value 5000000000000000000 --safe "$s3" --rpc "$url" --records "$tmp/records" --out "$tmp/failed.json" --yes > "$tmp/out.txt" 2> "$tmp/err.txt" || code=$?
[ "$code" = 3 ] && grep -q "It would FAIL on the latest block" "$tmp/out.txt" || fail "a payment of more than the Safe holds was not said to fail"
grep -q '^{"chainId": 31337, "to": "' "$tmp/out.txt" || fail "a signed transaction that failed its test was not printed"
[ ! -e "$tmp/failed.json" ] || fail "a transaction that failed its test was written to the file of --out"
echo "   a payment of more than the Safe holds: printed, said to fail, and not written to a file"
# The tool writes no file over another. A name that is taken is refused before the words are
# read (none are given here) and before the chain is asked, so tx.json stays as it is.
before="$(cat "$tmp/tx.json")"
for run in "pay --to $R1 --value 1 --safe $s3 --records $tmp/records --yes" "read --safe $s3"; do
  code=0
  # shellcheck disable=SC2086
  "$bin" $run --rpc "$url" --out "$tmp/tx.json" < /dev/null > "$tmp/out.txt" 2> "$tmp/err.txt" || code=$?
  [ "$code" = 1 ] && [ ! -s "$tmp/out.txt" ] && grep -q "tx.json exists already. Give another name, or remove it." "$tmp/err.txt" ||
    fail "a file that exists was not refused as the file of --out: $run ($(cat "$tmp/err.txt"))"
done
[ "$(cat "$tmp/tx.json")" = "$before" ] || fail "the file of an earlier run was changed"
echo "   a file that exists is not written over"

echo "== (d) two approvals: the member and an ordinary owner, who sends or signs"
passes w3 add-owner --owner "$A1" --safe "$s3"
send "$tmp/tx.json" "$A0"
passes w3 pay --to "$s3" --value 0 --data "$CHANGE_THRESHOLD_2" --safe "$s3"
send "$tmp/tx.json" "$A0"
same "$(owners "$s3")" "[$A1, $m3]" "owners"
same "$(threshold "$s3")" 2 "threshold"
refuses "needs the approval of 2 owners, and this gives 1" w3 pay --to "$R2" --value 100000000000000000 --safe "$s3"
passes w3 pay --to "$R2" --value 100000000000000000 --safe "$s3" --sender "$A1"
grep -qi "from $A1 only" "$tmp/out.txt" || fail "the tool did not say who must send"
# From another account the sender's approval does not count: the chain refuses the transaction, or
# includes it as failed (anvil does the second), and the Safe's nonce stays.
hash="$(rpc eth_sendTransaction "[{\"from\":\"$A0\",\"to\":\"$(field "$tmp/tx.json" to)\",\"data\":\"$(field "$tmp/tx.json" data)\",\"gas\":\"0xf4240\"}]" | sed -n 's/.*"result":"\(0x[0-9a-f]*\)".*/\1/p')"
if [ -n "$hash" ] && ! rpc eth_getTransactionReceipt "[\"$hash\"]" | grep -q '"status":"0x0"'; then
  fail "the chain carried out the sender's transaction from another account"
fi
same "$(balance "$R2")" 0 "balance of the receiver, after another account sent it"
send "$tmp/tx.json" "$A1"
same "$(balance "$R2")" 100000000000000000 "balance of the receiver, sent by the co-owner"
# The co-owner signs instead. First as a signed message (eth_sign on the chain's account, which
# puts the message prefix before the SafeTx hash): the Safe takes that with 4 added to its last
# byte, and as it came the test says that the transaction would fail.
safe_tx_hash() {
  tool w3 pay --to "$R2" --value "$1" --safe "$s3" --export --yes --rpc "$url" --records "$tmp/records" > /dev/null 2> "$tmp/err.txt"
  sed -n 's/^SafeTx hash: *//p' "$tmp/err.txt" | tail -n 1
}
hash="$(safe_tx_hash 1)"
signed="$(rpc eth_sign "[\"$A1\",\"$hash\"]" | sed -n 's/.*"result":"\(0x[0-9a-f]*\)".*/\1/p')"
code=0
tool w3 pay --to "$R2" --value 1 --safe "$s3" --with-signature "$A1:$signed" --rpc "$url" --records "$tmp/records" --yes > "$tmp/out.txt" 2> "$tmp/err.txt" || code=$?
[ "$code" = 3 ] || fail "a signed message with its last byte as it came: exit code $code, not a transaction that would fail"
case "$signed" in
  *1b) signed="${signed%1b}1f" ;;
  *1c) signed="${signed%1c}20" ;;
  *) fail "eth_sign gave no signature: $signed" ;;
esac
passes w3 pay --to "$R2" --value 1 --safe "$s3" --with-signature "$A1:$signed"
send "$tmp/tx.json" "$A0"
same "$(balance "$R2")" 100000000000000001 "balance of the receiver, signed by the co-owner as a message"
# Then a signature of the SafeTx hash itself, with no prefix (the key of anvil's second account,
# which is public): its last byte is 27 or 28, and the tool takes it as it is.
KEY1=0x59c6995e998f97a5a0044966f0945389dc9e86dae88c7a8412f4603b6b78690d
same "$(cast wallet address --private-key "$KEY1")" "$A1" "the account of the co-owner's key"
hash="$(safe_tx_hash 2)"
signed="$(cast wallet sign --no-hash --private-key "$KEY1" "$hash")"
case "$signed" in
  *1b | *1c) ;;
  *) fail "cast gave no signature that ends in 27 or 28: $signed" ;;
esac
passes w3 pay --to "$R2" --value 2 --safe "$s3" --with-signature "$A1:$signed"
send "$tmp/tx.json" "$A0"
same "$(balance "$R2")" 100000000000000003 "balance of the receiver, signed by the co-owner over the hash itself"

echo "== (i) offline: read, then an action from the state file, with no curl on the PATH"
"$bin" read --rpc "$url" --safe "$s3" --out "$tmp/state.json" > /dev/null
rm -f "$tmp/tx.json"
env -i PATH=/nonexistent "$bin" pay --to "$R3" --value 7 --state "$tmp/state.json" --safe "$s3" --sender "$A1" \
  --records "$tmp/records" --out "$tmp/tx.json" --yes < "$tmp/w3.words" > "$tmp/out.txt" 2> "$tmp/err.txt"
grep -q "Not tested: no --rpc was given" "$tmp/out.txt" || fail "the offline run did not say that nothing was tested"
grep -q "Nobody. The tool signed from the state file and sent nothing to any network." "$tmp/out.txt" || fail "the offline run did not say that nobody saw the transaction"
planned "2 of 2 owners must approve a transaction, if that is so before it"
send "$tmp/tx.json" "$A1"
same "$(balance "$R3")" 7 "balance of the receiver"

echo "== (f) words without a payment key in the member: register, then a payment"
refuses "Run the register command first" w6 pay --to "$R4" --value 1 --safe "$s6" --own-safe "$s6"
passes w6 register --own-safe "$s6"
planned "The recovery words' row 0. It is empty, as the endpoint says."
same "$(field "$tmp/tx.json" to)" "$m6" "the registration goes to the member"
send "$tmp/tx.json" "$A0"
sample register
key="$(words_key w6)"
row "$m6" "$WORDS" | grep -qi "${key#0x}, $s6, 0, 0, 8)" || fail "the words' row does not hold the words' key for the own Safe: $(row "$m6" "$WORDS")"
echo "   the words' row holds the key $key for $s6"
refuses "nothing to register" w6 register --own-safe "$s6"
fund "$s6"
passes w6 pay --to "$R4" --value 50000000000000000 --safe "$s6"
send "$tmp/tx.json" "$A0"
same "$(balance "$R4")" 50000000000000000 "balance of the receiver"
# register --replace: the words' row holds a key that does not pay from the wallet's own Safe. The
# tool can write only the words' own key, so here the row's key is that one, for the Safe that
# was the own one, and another Safe is named as the own one now. (A key of other words in the
# row: the unit tests.) The row was written before, which the member's digest takes in.
refuses "Run register with --replace" w6 register --own-safe "$s1"
passes w6 register --own-safe "$s1" --replace
planned "The recovery words' row 0. It holds the key $key, as the endpoint says. This takes that key's place."
send "$tmp/tx.json" "$A0"
row "$m6" "$WORDS" | grep -qi "${key#0x}, $s1, 0, 0, 8)" || fail "the words' row does not hold the key for the Safe that was named: $(row "$m6" "$WORDS")"
echo "   after register --replace the words' row holds the key for $s1"
# The key that was replaced approves nothing for its Safe any more.
refuses "Run the register command" w6 pay --to "$R4" --value 1 --safe "$s6" --own-safe "$s6"

echo "== (g) a shared Safe: register the words' key for it, then a transaction there"
passes w4 add-owner --owner "$m5" --safe "$s4"
send "$tmp/tx.json" "$A0"
same "$(owners "$s4")" "[$m5, $m4]" "owners of the shared Safe"
refuses "Run the register command --safe" w5 pay --to "$R5" --value 1 --safe "$s4"
passes w5 register --safe "$s4" --own-safe "$s5"
send "$tmp/tx.json" "$A0"
key="$(words_key w5)"
row "$m5" "$WORDS_1" | grep -qi "${key#0x}, $s4, 0, 0, 8)" || fail "the next row does not hold the words' key for the shared Safe: $(row "$m5" "$WORDS_1")"
echo "   the row after the words' row holds the key $key for $s4"
# A state file does not pick the Safe. Without --safe the tool signs for the wallet's own Safe
# only: a file about the shared Safe is refused until that Safe is named.
"$bin" read --rpc "$url" --safe "$s4" --out "$tmp/shared.json" > /dev/null
code=0
tool w5 pay --to "$R5" --value 1 --state "$tmp/shared.json" --own-safe "$s5" --records "$tmp/records" --yes > "$tmp/out.txt" 2> "$tmp/err.txt" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/out.txt" ] && grep -q "Without --safe this tool signs only for the wallet's own Safe" "$tmp/err.txt" ||
  fail "the tool signed for the Safe of a state file that was not named: $(cat "$tmp/err.txt")"
tool w5 pay --to "$R5" --value 1 --state "$tmp/shared.json" --safe "$s4" --own-safe "$s5" --records "$tmp/records" --out "$tmp/unsent.json" --yes > "$tmp/out.txt" 2> "$tmp/err.txt"
same "$(field "$tmp/unsent.json" to)" "$s4" "the Safe of the state file, signed for once it is named"
fund "$s4"
passes w5 pay --to "$R5" --value 30000000000000000 --safe "$s4"
send "$tmp/tx.json" "$A0"
same "$(balance "$R5")" 30000000000000000 "balance of the receiver"

echo "== (e) two members: one exports its part, the other puts the transaction together"
passes w4 pay --to "$s4" --value 0 --data "$CHANGE_THRESHOLD_2" --safe "$s4"
send "$tmp/tx.json" "$A0"
same "$(threshold "$s4")" 2 "threshold"
part="$(tool w5 pay --to "$R5" --value 20000000000000000 --safe "$s4" --export --yes --rpc "$url" --records "$tmp/records" 2> /dev/null)"
case "${part,,}" in
  "${m5,,}":0x*) ;;
  *) fail "--export did not print the member's part" ;;
esac
refuses "not for this transaction" w4 pay --to "$R5" --value 1 --safe "$s4" --with "$part"
passes w4 pay --to "$R5" --value 20000000000000000 --safe "$s4" --with "$part"
send "$tmp/tx.json" "$A0"
same "$(balance "$R5")" 50000000000000000 "balance of the receiver"

echo "== (k) a removal that lowers the threshold: both members approve, and one is left"
part="$(tool w5 remove-owner --owner "$m5" --safe "$s4" --export --yes --rpc "$url" --records "$tmp/records" 2> /dev/null)"
refuses "--threshold says that 1 of the Safe's owners must approve a transaction now, and the endpoint says 2." w4 remove-owner --owner "$m5" --safe "$s4" --with "$part" --threshold 1
passes w4 remove-owner --owner "$m5" --safe "$s4" --with "$part" --threshold 2
planned "1 of 1 owners must approve a transaction. The transaction itself sets this number. Before it: 2 of 2, as the endpoint says."
planned "The threshold goes down from 2 to 1"
send "$tmp/tx.json" "$A0"
same "$(owners "$s4")" "[$m4]" "owners after remove-owner"
same "$(threshold "$s4")" 1 "threshold"

echo "== (h) wrong words are refused before anything is signed"
refuses "have no key in the member" w2 pay --to "$R1" --value 1 --safe "$s3"
cut -d' ' -f1-11 "$tmp/w3.words" > "$tmp/short.words"
refuses "Recovery words are 12 or 24 words. 11 came" short pay --to "$R1" --value 1 --safe "$s3"
# One word more than a phrase: refused, and the first 12 are not taken alone.
sed 's/$/ zoo/' "$tmp/w3.words" > "$tmp/long.words"
refuses "Recovery words are 12 or 24 words. 13 came" long pay --to "$R1" --value 1 --safe "$s3"
# Words on several lines are the same words.
{ cut -d' ' -f1-5 "$tmp/w3.words"; echo; cut -d' ' -f6- "$tmp/w3.words"; } > "$tmp/lines.words"
same "$(tool lines addresses | sed -n 's/^Member: *//p')" "$m3" "member of w3's words on three lines"
sed 's/[a-z]*$/winterlock/' "$tmp/w3.words" > "$tmp/wrong.words"
refuses "Word 12 is not a word" wrong pay --to "$R1" --value 1 --safe "$s3"

echo "== (j) after a change of recovery words: the new words sign, with the Safe or the member named"
derived="$(tool w7 addresses | sed -n 's/^Member: *//p')"
[ "${derived,,}" != "${m7,,}" ] || fail "the new words give the member's address"
echo "   the new words alone give another member: $derived"
# Without a name the tool cannot know the Safe on a local chain, and says so. With the own Safe
# named it looks for the member where the words point, finds none, and says what to give.
refuses "On a local test chain the wallet's own Safe has another address" w7 pay --to "$R6" --value 1
refuses "give it with --member, or give the Safe with --safe" w7 pay --to "$R6" --value 1 --own-safe "$s7"
fund "$s7"
passes w7 pay --to "$R6" --value 11 --safe "$s7"
send "$tmp/tx.json" "$A0"
passes w7 pay --to "$R6" --value 22 --member "$m7" --own-safe "$s7"
send "$tmp/tx.json" "$A0"
same "$(balance "$R6")" 33 "balance of the receiver"
# The words that were replaced have no key there any more.
refuses "have no key in the member" w7old pay --to "$R6" --value 1 --safe "$s7"
refuses "do not manage the member" w7old register --safe "$s7" --member "$m7"

echo "== (l) swap-owner where the member is not the first of the Safe's owners"
same "$(owners "$s3")" "[$A1, $m3]" "owners before swap-owner"
passes w3 swap-owner --new-owner "$A2" --safe "$s3" --sender "$A1" --threshold 2
planned "2 of 2 owners must approve a transaction, if that is so before it"
send "$tmp/tx.json" "$A1"
same "$(owners "$s3")" "[$A1, $A2]" "owners after swap-owner"
same "$(threshold "$s3")" 2 "threshold"

echo "== the words are in nothing that the tool wrote or printed"
for w in w1 w2 w3 w4 w5 w6 w7 w7old; do
  if grep -rqF -- "$(cut -d' ' -f1-3 "$tmp/$w.words")" "$tmp/records" "$tmp/state.json" "$tmp/shared.json" "$tmp/unsent.json" "$tmp/tx.json" "$tmp/sent" "$tmp/out.txt" "$tmp/err.txt"; then
    fail "words of $w are in a file of the tool"
  fi
done

echo "== the app's encoder writes the same bytes for each of the $sent transactions"
(cd app && EXIT_CHECK_SENT="$tmp/sent" npx --no-install vitest run --dir ../exit/check calldata)

echo "== the tool as released refuses a local chain"
code=0
"$released" read --rpc "$url" --safe "$s3" --out "$tmp/never.json" > /dev/null 2> "$tmp/err.txt" || code=$?
[ "$code" = 1 ] && grep -q "signs only for the test networks" "$tmp/err.txt" && [ ! -e "$tmp/never.json" ] || fail "the released tool read a local chain"
code=0
"$released" pay --to "$R1" --value 1 --safe "$s6" --rpc "$url" --records "$tmp/records" < "$tmp/w6.words" > /dev/null 2> "$tmp/err.txt" || code=$?
[ "$code" = 1 ] && grep -q "signs only for the test networks" "$tmp/err.txt" || fail "the released tool signed for a local chain"
code=0
"$released" register --rpc "$url" --own-safe "$s6" < "$tmp/w6.words" > /dev/null 2> "$tmp/err.txt" || code=$?
[ "$code" = 2 ] && grep -q "no option --own-safe" "$tmp/err.txt" || fail "the released tool knows --own-safe"

echo "== ok"
