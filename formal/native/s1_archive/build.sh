#!/bin/sh
# Build each import layer before starting the next one.
set -eu
set -f
pkg=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tree=$1 jobs=$2 layers=$3
verify() {
    group=${1%/*} name=${1#*/}
    echo "Checking $group $name"
    if ! sh "$pkg/replay.sh" "$tree" "$group" "$name" >"$tree/$1.log" 2>&1; then
        echo "failed $group $name" >&2
        tail -c 2000 "$tree/$1.log" >&2
        exit 1
    fi
}
join_batch() {
    failed=0
    for pid in $pids; do wait "$pid" || failed=1; done
    test "$failed" = 0
    pids='' pending=0
}
while IFS= read -r layer; do
    pids='' pending=0
    for key in $layer; do
        verify "$key" </dev/null &
        pids="$pids $!"
        pending=$((pending+1))
        if [ "$pending" -ge "$jobs" ]; then join_batch; fi
    done
    join_batch
done <"$layers"
