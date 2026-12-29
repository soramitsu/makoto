#!/bin/sh
# Only names emitted by the validated, acyclic import schedule are used
# as paths. Keep the compiler and kernel transcripts in module order.
set -eu
set -f
tree=$1 logs=$2 jobs=$3
cd "$tree"
export LEAN_PATH="$tree" LEAN_NUM_THREADS=1
memory=6800
if [ "${4:-}" = --transfer ]; then memory=15000; fi
run_lean() { lean -j1 -s131072 "-M$memory" -DwarningAsError=true "$@"; }
verify() {
    file=$(printf %s "$1" | tr . /)
    echo "Checking $1"
    # These reductions run the embedded checker on full certificate rows.
    case "$1" in
        DataCertCalls|DataCertMoves) memory=15000 ;;
        ProductOuter|ProductInnerA|ProductInnerB) memory=12800 ;;
    esac
    if ! run_lean -o "$file.olean" "$file.lean" >"$logs/$1.log" 2>&1 ||
       ! leanchecker "$1" >>"$logs/$1.log" 2>&1; then
        tail -c 3500 "$logs/$1.log" >&2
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
    for name in $layer; do
        verify "$name" </dev/null &
        pids="$pids $!"
        pending=$((pending+1))
        if [ "$pending" -ge "$jobs" ]; then join_batch; fi
    done
    join_batch
done <"$logs/layers"
if [ "${4:-}" = --modules-only ]; then exit 0; fi
memory=6800
run_lean --stdin <"$logs/check.lean" >"$logs/audit"
