#!/usr/bin/env bash
# Run the C harness in an isolated directory. Makoto supplies the protocol
# and mutated sources and checks every response, status and diagnostic.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --history DIR [--sanitize | --module ObservedHistory|ObservedOwnership|HistoryReplay|CleanReplay]" >&2
    exit 2
}
[[ $# -ge 2 && $# -le 4 && $1 == --history ]] || usage
if [[ $# == 3 && $3 != --sanitize ]]; then usage; fi
if [[ $# == 4 ]]; then
    [[ $3 == --module ]] || usage
    case $4 in
        ObservedHistory|ObservedOwnership|HistoryReplay|CleanReplay) ;;
        *) usage ;;
    esac
fi
history=$(cd "$2" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/retry-ledger.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RETRY_LEDGER:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RETRY_LEDGER="$work/target/debug/retry_ledger"
fi
if [[ $# == 4 ]]; then
    "$RETRY_LEDGER" "$4" "$history/retries.json" "$history/allocations.json" \
        "$history/clean.json" "$history/clean_allocations.json" "$here/../$4.lean.inc"
    exit 0
fi
ccflags=(-std=c11 -O2 -Wall -Wextra -Werror)
normal=("${ccflags[@]}")
if [[ $# == 3 ]]; then
    normal+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
fi
cp "$here/../retry_execution.c" "$work/"
harness="$work/retry_execution.c"
tool=$RETRY_LEDGER
source_file="$history/process.c"
rows="$history/retries.json"
clean="$history/clean.json"
"$tool" source "$source_file" > "$work/process.c"
"$tool" validate "$rows"
cc "${normal[@]}" "$harness" -o "$work/replay"
"$tool" input "$rows" > "$work/retry.in"
"$work/replay" < "$work/retry.in" > "$work/retry.out" 2> "$work/retry.err"
test ! -s "$work/retry.err"
"$tool" compare "$rows" "$work/retry.out" "$here/controls.json" > "$work/allocations.json"
prior=("$rows" "$work/allocations.json" "$clean")
"$tool" clean-input "${prior[@]}" > "$work/clean.in"
"$work/replay" --clean < "$work/clean.in" > "$work/clean.out" 2> "$work/clean.err"
test ! -s "$work/clean.err"
"$tool" clean-compare "${prior[@]}" "$work/clean.out" "$here/controls.json" > "$work/clean_allocations.json"
"$tool" match "${prior[@]}" "$work/clean_allocations.json"
for row in 1 59 2; do
    "$tool" change "$row" "$source_file" > "$work/process.c"
    cc "${ccflags[@]}" "$harness" -o "$work/changed"
    mode=retry
    command=("$work/changed")
    if [[ $row == 2 ]]; then mode=clean; command+=(--clean); fi
    rc=0
    "${command[@]}" < "$work/$mode.in" > "$work/changed.out" 2> "$work/changed.err" || rc=$?
    "$tool" refusal "$row" "$harness" "$work/$mode.out" "$work/changed.out" "$work/changed.err" "$rc"
done
cp "$work/allocations.json" "$work/clean_allocations.json" "$history/"
