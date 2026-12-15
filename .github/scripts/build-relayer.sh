#!/usr/bin/env bash
# Trusted main only. Fetch exactly the privately reviewed revision, and use
# this public checkout for its loopback fixture. No private checkout output,
# revision or install logs may reach public CI or the shared caches.
set -euo pipefail
set +x
: "${RELAYER_REPO_KEY:?}" "${RUNNER_TEMP:?}" "${GITHUB_ENV:?}"
if [[ ! ${RELAYER_REVISION:-} =~ ^[0-9a-f]{40}$ ]]; then
  echo '::error::Configure the reviewed RELAYER_REVISION before running trusted tests.'
  exit 1
fi
dir="$(mktemp -d -p "$RUNNER_TEMP" relayer.XXXXXXXX)"
root="$(git rev-parse --show-toplevel)"
git init --quiet "$dir"
umask 077
ssh="$(mktemp -d -p "$RUNNER_TEMP")"
trap 'rm -rf "$ssh"' EXIT
printf '%s\n' "$RELAYER_REPO_KEY" > "$ssh/key"
unset RELAYER_REPO_KEY
# GitHub's published host key (api.github.com/meta)
printf '%s\n' 'github.com ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIOMqqnkVzrm0SdG6UOoqKLsabgH5C9okWi0dh2l9GKJl' > "$ssh/known_hosts"
ok=1
GIT_SSH_COMMAND="ssh -i $ssh/key -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes -o UserKnownHostsFile=$ssh/known_hosts -o LogLevel=QUIET" \
  git -C "$dir" fetch --quiet --depth 1 --no-tags git@github.com:winterlock-eth/relayer.git "$RELAYER_REVISION" > /dev/null 2>&1 || ok=0
rm -rf "$ssh"
if [[ $ok != 1 ]] || ! git -C "$dir" checkout --quiet --detach FETCH_HEAD >/dev/null 2>&1 ||
   [[ $(git -C "$dir" rev-parse HEAD) != "$RELAYER_REVISION" ]]; then
  echo '::error::Cannot load the reviewed relayer revision with the read-only deploy key.'
  exit 1
fi
unset RELAYER_REVISION
cd "$dir"
# The submodule is deliberately uninitialized. The private fixture must
# exercise the exact public app, contracts and generated Wasm under review.
if [[ -d winterlock ]]; then rmdir winterlock; fi
ln -s "$root" winterlock
if ! npm ci --no-audit --no-fund --cache "$RUNNER_TEMP/relayer-npm" >/dev/null 2>&1; then
  echo '::error::Cannot install the reviewed relayer dependencies.'
  exit 1
fi
test -f scripts/flat-dev.mjs
echo "RELAYER_DIR=$dir" >> "$GITHUB_ENV"
