#!/usr/bin/env bash
# Compare the public admin certificate on the key custodian's machine.
set -euo pipefail
umask 077
usage() {
    echo "Usage: $0 KEYSTORE.p12 [--password-file FILE]" >&2
    exit 2
}
[[ $# == 1 || ( $# == 3 && $2 == --password-file ) ]] || usage
[[ -f $1 && -r $1 ]] || { echo "Cannot read keystore" >&2; exit 2; }
password_args=()
if (( $# == 3 )); then
    [[ -f $3 && -r $3 && -s $3 ]] || { echo "Password file must be readable and nonempty" >&2; exit 2; }
    password_args=(-storepass:file "$3")
    # Never fall back to reading a password from the caller's stdin.
    exec </dev/null
elif [[ ! -t 0 || ! -t 1 ]]; then
    echo "Use a private terminal or supply --password-file FILE" >&2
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
# Let keytool handle the password directly. Export only the public certificate.
"$keytool" -exportcert -storetype PKCS12 -keystore "$1" -alias winterlock-admin \
    "${password_args[@]}" -file "$work/admin.der"
actual=$(sha256sum "$work/admin.der")
if [[ ${actual%% *} != "$expected" ]]; then
    echo 'MISMATCH. Stop and check the admin signing identity.' >&2
    exit 1
fi
echo "MATCH. The winterlock-admin certificate matches the release pin ($expected)."
