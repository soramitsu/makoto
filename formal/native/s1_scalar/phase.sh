#!/bin/sh
# Stage one layer of the scalar replay. All four exercise runs are separate
# from both theorem compilation and the transitive axiom checks.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
sources=$here/../../lean/audit/S1
phase=$1 tree=$2 work=$3 jobs=$4 action=$5
case "$action" in check|stage) ;; *) exit 2;; esac
names=$("$S1_SCALAR" modules "$phase")
# The module names are fixed by the scalar checker.
# shellcheck disable=SC2086
set -- $names
proof=$1 exercise=$2
shift 2

replay() {
    echo "Checking $1 $2"
    log=$tree/$1/$2.log
    if ! sh "$here/../s1_archive/replay.sh" "$tree" "$1" "$2" >"$log" 2>&1; then
        tail -c 2000 "$log" >&2
        return 1
    fi
}

cp "$sources/$exercise.lean" "$tree/shared/"
for name do
    cp "$sources/$name.lean" "$tree/shared/"
    if [ "$action" = check ]; then replay shared "$name"; fi
done

local_lean() {
    dest=$1
    shift
    if ! lean -j1 -s131072 -M6500 -DwarningAsError=true "$@" >"$dest" 2>&1; then
        tail -c 2400 "$dest" >&2
        return 1
    fi
}

packet() (
    table=$1
    cd "$tree/$table"
    cp "$work/$table/$phase.lean" "$proof.lean"
    cp "$tree/shared/$exercise.lean" .
    if [ "$action" = stage ]; then exit 0; fi
    replay "$table" "$proof"
    export LEAN_PATH="$tree/$table:$tree/shared" LEAN_NUM_THREADS=1
    local_lean "$proof.audit" --stdin <"$here/audits/$phase.lean.in"
    local_lean "$exercise.result" --run "$exercise.lean"
    cat "$proof.audit" "$exercise.result"
)
join_batch() {
    failed=0
    for pid in $pids; do wait "$pid" || failed=1; done
    test "$failed" = 0
    pids='' pending=0
}
pids='' pending=0
for table in minimum distance loop rec; do
    packet "$table" </dev/null &
    pids="$pids $!"
    pending=$((pending+1))
    if [ "$pending" -ge "$jobs" ]; then join_batch; fi
done
join_batch
