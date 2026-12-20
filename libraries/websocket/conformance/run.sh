#!/bin/sh
# The whole websocket conformance run, loopback only. Run from libraries/websocket:
#
#   sh conformance/run.sh
#
# Builds the two conformance binaries with the frozen compiler, makes a throwaway
# test PKI in target/tls (libraries/tokio/conformance/make_certs.sh, deleted at the
# end), then runs every driver (MODE 4 of the server is the actix_web front: actix_web
# writes the 101 and hands the stream to ws_io). Exit status 0 only if every driver
# passed.
set -u
here=$(pwd)
export XDG_CACHE_HOME="$here/target/xdg-cache"
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
PY=/opt/homebrew/bin/python3.12
SERVER=conformance/server/target/debug/websocket_server_conformance
CLIENT=conformance/client/target/debug/websocket_client_conformance
failed=0

step() {
  echo "== $*"
  "$@"
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "!! exit $status: $*"
    failed=$((failed + 1))
  fi
}

(cd conformance/server && $K --package . build) > target/conformance-build-server.log 2>&1 \
  || { echo "server build failed: target/conformance-build-server.log"; exit 1; }
tail -1 target/conformance-build-server.log
(cd conformance/client && $K --package . build) > target/conformance-build-client.log 2>&1 \
  || { echo "client build failed: target/conformance-build-client.log"; exit 1; }
tail -1 target/conformance-build-client.log

rm -rf target/tls
sh ../tokio/conformance/make_certs.sh target/tls > target/conformance-certs.log 2>&1 \
  || { echo "test PKI failed: target/conformance-certs.log"; exit 1; }

cd conformance
step $PY server_peer.py "../$SERVER" 1 300 0
step $PY server_peer.py "../$SERVER" 2 100 1
step $PY server_peer.py "../$SERVER" 3 100 2
step $PY server_peer.py "../$SERVER" 1 0 3
step $PY server_peer.py "../$SERVER" 4 100 0 ../target/tls
step $PY server_peer.py "../$SERVER" 1 0 3 ../target/tls
step $PY server_peer.py "../$SERVER" 5 100 4
step $PY server_peer.py "../$SERVER" 6 100 4 ../target/tls
step $PY node_interop.py "../$SERVER" 0
step $PY node_interop.py "../$SERVER" 1
step $PY node_interop.py "../$SERVER" 4
step $PY client_peer.py "../$CLIENT" 1 200
cd "$here"

rm -rf target/tls
echo "== drivers failed: $failed"
[ "$failed" -eq 0 ]
