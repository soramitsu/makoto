#!/usr/bin/env bash
# A single peer for the Core audit or two overlapping peers for the call audit.
set -euo pipefail
loop=$1
server=$2
mode=${3:-peers}
case $mode in peers) limit=2 ;; text|binary) limit=1 ;; *) exit 2 ;; esac
peer_port=$("$loop" port)
(
    cd "$(dirname "$server")"
    export ECHO_PORT=$peer_port ECHO_LIMIT=$limit
    exec "$server" </dev/null
) &
pid=$!
trap 'kill "$pid" 2>/dev/null || :; wait "$pid" 2>/dev/null || :' EXIT
"$loop" "$mode" "$peer_port"
for ((i=0;i<200;i++)); do
    if ! kill -0 "$pid" 2>/dev/null; then break;fi
    sleep 0.05
done
if kill -0 "$pid" 2>/dev/null;then exit 1;fi
trap - EXIT
wait "$pid"
