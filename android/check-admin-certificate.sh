#!/usr/bin/env bash
# Run in a private terminal on the key custodian's machine.
set -euo pipefail
umask 077
if [[ $# != 1 || ! -f $1 || ! -t 0 || ! -t 1 ]]; then
    echo "Usage in a private terminal: $0 /path/to/keystore.p12" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
expected=$(python3 - "$here/release/policy.json" <<'PY'
import json, sys
with open(sys.argv[1]) as policy:
    print(json.load(policy)["variants"]["admin"]["certificateSha256"])
PY
)
[[ $expected =~ ^[0-9a-f]{64}$ ]] || { echo "Invalid admin certificate pin" >&2; exit 1; }
keytool=keytool
if [[ -n ${JAVA_HOME:-} ]]; then keytool="$JAVA_HOME/bin/keytool"; fi
work=$(mktemp -d)
trap 'rm -f -- "$work/admin.der"; rmdir -- "$work"' EXIT
# Let keytool prompt directly. Export only the public X.509 certificate.
"$keytool" -exportcert -storetype PKCS12 -keystore "$1" -alias winterlock-admin -file "$work/admin.der"
actual=$(sha256sum "$work/admin.der")
if [[ ${actual%% *} != "$expected" ]]; then
    echo 'MISMATCH. Stop and check the admin signing identity.' >&2
    exit 1
fi
echo "MATCH. The winterlock-admin certificate matches the release pin ($expected)."
