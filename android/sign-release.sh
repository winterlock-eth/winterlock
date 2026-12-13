#!/usr/bin/env bash
# Sign a reviewed, independently rebuilt candidate. See RELEASE.md for the offline procedure.
set -euo pipefail
umask 077
here="$(cd "$(dirname "$0")" && pwd)"
exec python3 -B "$here/release/sign.py" "$@"
