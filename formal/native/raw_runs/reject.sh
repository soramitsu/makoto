#!/bin/sh
# In each new directory compile only the dependency chain that connects
# the changed definition to the theorem. Require failure inside its span.
set -eu
assets=$1 bin=$2 work=$3 kind=$4 jobs=$5
driver=${6:-}
tree=$work/lean
plan=$assets/$kind.controls.json
export LEAN_NUM_THREADS=1
lean_run() { lean -j1 -s131072 -M6800 "$@"; }
mkdir "$work/proofs"
reject() (
    label=$1
    shift
    folder=$work/proofs/$label
    mkdir "$folder"
    cd "$folder"
    export LEAN_PATH="$folder:$tree"
    if [ -n "$driver" ]; then
        "$driver" proof "$kind" "$assets/plans.json" "$label" "$tree/$1.lean" >"$1.lean"
    else
        "$bin" "$tree/$1.lean" lean-edit "$plan" "$label" >"$1.lean"
    fi
    while [ "$#" -gt 1 ]; do
        lean_run -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
            { tail -c 1800 "$1.log" >&2; exit 1; }
        shift
        cp "$tree/$1.lean" .
    done
    mv "$1.lean" complete
    if [ -n "$driver" ]; then
        "$driver" candidate "$kind" "$assets/plans.json" "$label" complete >cut.txt
        read -r lower upper <cut.txt
        tail -n +2 cut.txt >"$1.lean"
    else
        "$bin" complete theorem "$plan" "$label" >"$1.lean"
    fi
    if lean_run "$1.lean" >failure.log 2>&1; then
        echo "Accepted $label" >&2
        exit 1
    fi
    if [ -n "$driver" ]; then
        "$driver" errors "$1" failure.log "$lower" "$upper" ||
            { tail -c 1800 failure.log >&2; exit 1; }
        printf '%s rejected %s\n' "$theorem" "$label" >"$folder/rejection"
    else
        "$bin" complete theorem "$plan" "$label" failure.log >"$folder/rejection" ||
            { tail -c 1800 failure.log >&2; exit 1; }
    fi
)
# Finish both checks before collecting the next pair. The output follows
# the original proof order even if a later failure is diagnosed first.
set -f
previous=
while read -r label theorem modules; do
    echo "Checking rejection of $label by $theorem"
    # Module names are whitespace-delimited in the trusted schedule.
    # shellcheck disable=SC2086
    reject "$label" $modules </dev/null &
    current=$!
    if [ "$jobs" = 1 ]; then
        wait "$current"
    elif [ -z "$previous" ]; then
        previous=$current
    else
        failed=0
        wait "$previous" || failed=1
        wait "$current" || failed=1
        test "$failed" = 0
        previous=
    fi
done <"$assets/$kind.proofs"
if [ -n "$previous" ]; then wait "$previous"; fi
while read -r label rest; do
    test -n "$rest"
    cat "$work/proofs/$label/rejection"
done <"$assets/$kind.proofs" >"$tree/rejected.log"
cat "$tree/rejected.log"
