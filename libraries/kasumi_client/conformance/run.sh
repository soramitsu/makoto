#!/bin/sh
# The kasumi_client conformance run as one command (from the kasumi_client package directory):
#   sh conformance/run.sh [--slow] [--leak CALLS]
# Builds the driver with the frozen compiler, makes a throwaway PKI under target/conf-pki
# (with tonic's make_certs.sh), runs conformance/run.py against the Kasumi-shaped Node
# server on loopback, deletes the PKI.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
K=${K:-/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu}
export XDG_CACHE_HOME="$here/target/xdg-cache"
pki="$here/target/conf-pki"
rm -rf "$pki"
(cd "$here/conformance/client" && "$K" --package . build)
sh "$here/../tonic/conformance/make_certs.sh" "$pki"
status=0
/opt/homebrew/bin/python3.12 "$here/conformance/run.py" \
  "$here/conformance/client/target/debug/kasumi_client_conformance" "$pki" "$@" || status=$?
rm -rf "$pki"
exit $status
