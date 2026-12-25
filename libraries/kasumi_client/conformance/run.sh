#!/bin/sh
# The kasumi_client conformance run as one command (from the kasumi_client package directory):
#   sh conformance/run.sh [--slow] [--leak CALLS]
# SKIP_BUILD=1 drives the drivers that are already built (no compiler run).
# Builds the two drivers with the frozen compiler, makes a throwaway PKI under
# target/conf-pki (with tonic's make_certs.sh), then on loopback only: peer_test.js (the
# shared peer's own tests), run.py (the driver against server.js and peer.js) and files.py
# (kasumi_client_files on real files and a whole profile). Deletes the PKI.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
K=${K:-/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu}
export XDG_CACHE_HOME="$here/target/xdg-cache"
pki="$here/target/conf-pki"
rm -rf "$pki"
if [ "${SKIP_BUILD:-}" != 1 ]; then
  (cd "$here/conformance/client" && "$K" --package . build)
  (cd "$here/files/conformance/client" && "$K" --package . build)
fi
sh "$here/../tonic/conformance/make_certs.sh" "$pki"
status=0
/opt/homebrew/bin/node "$here/conformance/peer_test.js" "$pki" || status=$?
/opt/homebrew/bin/python3.12 "$here/conformance/run.py" \
  "$here/conformance/client/target/debug/kasumi_client_conformance" "$pki" "$@" || status=$?
/opt/homebrew/bin/python3.12 "$here/conformance/files.py" \
  "$here/files/conformance/client/target/debug/kasumi_client_files_conformance" "$pki" || status=$?
rm -rf "$pki"
exit $status
