#!/usr/bin/env bash
# Writes check/calldata.json: calls of execTransaction and of a member's edit, each with its
# calldata as Foundry's `cast calldata` encodes it. The crate's tests compare the tool's own
# encoder with these bytes (src/abi.rs), and check/test/calldata.test.ts compares them with the
# encoder the app uses (viem, with the app's ABIs). Run it again only to add a case: the values
# are fixed, so the file comes out the same.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.foundry/bin:$PATH"

EXEC="execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)"
EDIT="edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),(uint64,bytes),bytes,uint128)"
ZERO=0x0000000000000000000000000000000000000000
LEAN160=0x74243644039c4ae8ac0830a06dc0536f66f8ea3da79889af76133e445ec30eba

# bytes N SEED: N bytes as hexadecimal, byte i being 31 * i + SEED.
bytes() {
  local out=0x i h
  for ((i = 0; i < $1; i++)); do
    printf -v h '%02x' $(((i * 31 + $2) & 255))
    out+=$h
  done
  printf '%s' "$out"
}

# exec NAME TO VALUE DATA OPERATION SAFETXGAS BASEGAS GASPRICE GASTOKEN REFUNDRECEIVER SIGNATURES
exec_case() {
  local name="$1"
  shift
  printf '    {\n      "name": "%s",\n      "to": "%s",\n      "value": "%s",\n      "data": "%s",\n      "operation": %s,\n' "$name" "$1" "$2" "$3" "$4"
  printf '      "safeTxGas": "%s",\n      "baseGas": "%s",\n      "gasPrice": "%s",\n      "gasToken": "%s",\n      "refundReceiver": "%s",\n' "$5" "$6" "$7" "$8" "$9"
  printf '      "signatures": "%s",\n      "calldata": "%s"\n    }' "${10}" "$(cast calldata "$EXEC" "$@")"
}

# edit NAME SIGNER TARGET PROFILE MATERIAL SCOPE START HEIGHT RIGHTS DEADLINE PROOF POSSESSION SURVIVOR
edit_case() {
  local name="$1"
  shift
  printf '    {\n      "name": "%s",\n      "signer": "%s",\n      "target": "%s",\n' "$name" "$1" "$2"
  printf '      "key": { "profile": "%s", "material": "%s", "scope": "%s", "start": %s, "height": %s, "rights": %s },\n' "$3" "$4" "$5" "$6" "$7" "$8"
  printf '      "deadline": "%s",\n      "proof": "%s",\n      "possession": "%s",\n      "survivor": "%s",\n' "$9" "${10}" "${11}" "${12}"
  printf '      "calldata": "%s"\n    }' "$(cast calldata "$EDIT" "$1" "$2" "($3,$4,$5,$6,$7,$8)" "($9,${10})" "${11}" "${12}")"
}

{
  printf '{\n  "description": "Calldata as Foundry'"'"'s cast encodes it (cast calldata, %s), written by exit/check/calldata-fixtures.sh. The values are made up: byte i of a byte string is 31 * i plus a number.",\n' "$(cast --version | sed -n 's/^cast Version: //p')"
  printf '  "execTransaction": [\n'
  exec_case "a payment without data, and a signature of 65 bytes" \
    0x00000000000000000000000000000000000c0001 250000000000000000 0x 0 0 0 0 "$ZERO" "$ZERO" "$(bytes 65 1)"
  printf ',\n'
  exec_case "a call with 68 bytes of data, and one member's part of 7,357 bytes" \
    0x00000000000000000000000000000000000c0002 0 "$(bytes 68 2)" 0 0 0 0 "$ZERO" "$ZERO" "$(bytes 7357 3)"
  printf ',\n'
  exec_case "data and signatures of whole words, and every other field set" \
    0x00000000000000000000000000000000000c0003 115792089237316195423570985008687907853269984665640564039457584007913129639935 "$(bytes 32 4)" 1 100000 21000 3 \
    0x00000000000000000000000000000000000000aa 0x00000000000000000000000000000000000000bb "$(bytes 96 5)"
  printf ',\n'
  exec_case "one byte of data, and two parts of 65 bytes" \
    0x00000000000000000000000000000000000c0004 1 0x01 0 0 0 0 "$ZERO" "$ZERO" "$(bytes 130 6)"
  printf '\n  ],\n  "edit": [\n'
  edit_case "a payment key in the words' row, with proofs of the two key types' sizes" \
    0 55340232221128654848 "$LEAN160" "$(bytes 32 7)" 0x00000000000000000000000000000000005afe01 0 0 8 1800003600 "$(bytes 4660 8)" "$(bytes 6812 9)" 0
  printf ',\n'
  edit_case "short proofs, and every other field set" \
    18446744073709551616 18446744073709551621 "$(bytes 32 10)" "$(bytes 32 11)" 0x00000000000000000000000000000000005afe02 7 3 24 18446744073709551615 "$(bytes 1 12)" "$(bytes 33 13)" \
    340282366920938463463374607431768211455
  printf ',\n'
  edit_case "a removal: an empty key, a grant of whole words and no possession" \
    0 55340232221128654849 0x0000000000000000000000000000000000000000000000000000000000000000 0x0000000000000000000000000000000000000000000000000000000000000000 "$ZERO" 0 0 0 1800003600 "$(bytes 64 14)" 0x 0
  printf '\n  ]\n}\n'
} > calldata.json
echo "wrote $(pwd)/calldata.json: $(wc -c < calldata.json) bytes"
