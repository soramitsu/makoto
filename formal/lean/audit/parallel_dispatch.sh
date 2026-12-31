#!/usr/bin/env bash
set -euo pipefail
. "$(dirname "$0")/parallel/run.sh"
work=
prepare
export LEAN_PATH="$work:$imports"
mkdir "$work/audit" "$work/dispatch"
cp "$here/probe/dispatch.h" "$work/dispatch/"
cp "$here/probe/dispatch.c" "$work/harness.c"
cp "$audit"/Parallel{ChunkWords,Map,Dispatch}.lean "$work/audit/"
prove "$work" audit/ParallelChunkWords
prove "$work" audit/ParallelMap

check_dispatch() {
    local label=$1 source=$2 plan=$3
    lift_dispatch "$source" "$plan" > "$work/audit/ParallelDispatchSource.lean"
    build_unit "$work" audit/ParallelDispatchSource
    if [[ $label == production ]]; then
        prove "$work" audit/ParallelDispatch
        echo 'Lean accepted and independently replayed the production dispatch proof'
    else
        reject "$work" audit/ParallelDispatch '[0-9]+'
        echo "Lean rejected $label"
    fi
}
check_c() {
    local platform=$1 label=$2 source=$3 status=0
    cp "$source" "$work/parallel.c"
    cc -std=c11 -Wall -Wextra -Werror "$platform" -I "$work" "$work/harness.c" -o "$work/test"
    (cd "$work" && ./test) > "$work/c.log" 2>&1 || status=$?
    if [[ $label == *production ]]; then
        [[ $status == 0 ]] || abort "C rejected $label"
        echo "Compiled C accepted $label"
    else
        [[ $status != 0 ]] || abort "C accepted $label"
        echo "Compiled C rejected $label"
    fi
}
control() {
    edit "$dispatcher" "$2" "$3" > "$work/$1.c"
    check_dispatch "$1" "$work/$1.c" "$emitter"
    labels+=("$1")
}
labels=()
check_dispatch production "$dispatcher" "$emitter"
control 'zero-worker dispatch' 'chunks >= 4' 'chunks >= 0'
control 'incorrect worker clamp' 'chunks = 32;' 'chunks = 31;'
control 'wrong remainder computation' 'remainder = job->count % job->chunks' 'remainder = job->count / job->chunks'
control 'swapped callback interval' 'job->in, first, count, job->args' 'job->in, count, first, job->args'
control 'empty scalar fallback' 'kernel(out, in, 0, count, args)' 'kernel(out, in, 0, 0, args)'
edit "$emitter" 'if count < 16 { return 0; }' 'if count < 0 { return 0; }' > "$work/grain.mkt"
check_dispatch 'zero-step grain admission' "$dispatcher" "$work/grain.mkt"
check_c -D__APPLE__=1 production "$dispatcher"
for label in "${labels[@]}"; do check_c -D__APPLE__=1 "$label" "$work/$label.c"; done
check_c -U__APPLE__ 'scalar production' "$dispatcher"
