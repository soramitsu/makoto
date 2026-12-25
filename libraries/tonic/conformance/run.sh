#!/bin/sh
# The tonic conformance run as one command (from the tonic package directory):
#   sh conformance/run.sh [--leak CALLS]
# SKIP_BUILD=1 drives the driver that is already built (no compiler run).
# Builds the driver with the frozen compiler, makes a throwaway PKI under target/conf-pki,
# runs conformance/run.py against the Node HTTP/2 server on loopback, deletes the PKI.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
K=${K:-/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu}
export XDG_CACHE_HOME="$here/target/xdg-cache"
pki="$here/target/conf-pki"
rm -rf "$pki"
[ "${SKIP_BUILD:-}" = 1 ] || (cd "$here/conformance/client" && "$K" --package . build)
sh "$here/conformance/make_certs.sh" "$pki"
status=0
/opt/homebrew/bin/python3.12 "$here/conformance/run.py" \
  "$here/conformance/client/target/debug/tonic_conformance" "$pki" "$@" || status=$?
rm -rf "$pki"
exit $status
