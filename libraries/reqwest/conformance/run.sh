#!/bin/sh
# Build the conformance driver, make a throwaway test PKI and run the loopback
# matrix. Everything listens on 127.0.0.1 (the connect-timeout cases dial
# 127.0.0.2, which macOS routes to lo0 and never answers); nothing leaves the
# machine. The PKI is made fresh in a new directory under target/ on every run
# and deleted when the run ends.
#
#   sh conformance/run.sh [NAME_SUBSTRING ...]
#
# K overrides the compiler (default: the frozen 0.2 kamotsu).
set -eu
pkg=$(cd "$(dirname "$0")/.." && pwd)
K=${K:-/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu}
export XDG_CACHE_HOME="$pkg/target/xdg-cache"
(cd "$pkg/conformance/client" && "$K" --package . build)
mkdir -p "$pkg/target"
pki=$(mktemp -d "$pkg/target/pki.XXXXXX")
trap 'rm -rf "$pki"' EXIT
sh "$pkg/conformance/make_certs.sh" "$pki" > "$pkg/target/make_certs.log" 2>&1
cd "$pkg"
status=0
/opt/homebrew/bin/python3.12 -I conformance/matrix.py conformance/client/target/debug/reqwest_conformance "$pki" "$@" || status=$?
exit "$status"
