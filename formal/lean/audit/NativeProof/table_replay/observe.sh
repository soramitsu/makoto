#!/usr/bin/env bash
# Replay the C operations and keep allocation addresses out of exports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [[ ( $# != 3 && $# != 4 ) || ( ${1:-} != cases && ${1:-} != capture ) || ( $# == 4 && ${4:-} != --sanitize ) ]]; then
    echo "usage: $0 cases|capture TABLE_CASES_JSON PROCESS_C [--sanitize]" >&2
    exit 2
fi
mode=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/table-capture.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -- "$2" "$work/cases.json"
cp -- "$3" "$work/process.c"
cp "$here/../table_cases.c" "$work/"
if [[ -z ${TABLE_REPLAY:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    TABLE_REPLAY="$work/target/debug/table_replay"
fi
cd "$work"
"$TABLE_REPLAY" inputs cases.json > commands
# All executions require the reviewed translation before invoking C.
"$TABLE_REPLAY" mutants process.c table_cases.c
flags=(-std=c11 -O2 -Wall -Wextra -Werror)
extra=()
if [[ $mode == capture ]]; then extra+=(-DCAPTURE_TABLE_DESCRIPTORS); fi
if [[ $# == 4 ]]; then
    extra+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
fi
cc "${flags[@]}" ${extra[@]+"${extra[@]}"} table_cases.c -o observe
./observe < commands > lines 2> records
# Validate the one-JSON-object-per-line framing without reformatting
# numbers or coercing booleans before native comparison.
"$TABLE_REPLAY" proof-lines lines > actual.json
if [[ $mode == capture ]]; then
    "$TABLE_REPLAY" compare cases.json actual.json >/dev/null
    "$TABLE_REPLAY" capture actual.json records
    exit 0
fi
test ! -s records
"$TABLE_REPLAY" verify cases.json actual.json > requests
for call in 7 16 22 2 4; do
    cp "edit$call.c" process.c
    cc "${flags[@]}" table_cases.c -o observe
    status=0
    ./observe < commands > altered 2> err || status=$?
    test "$status" = 1
    cmp "edit$call.c.err" err
    head -n "$((call-1))" lines > prefix
    head -n "$((call-1))" altered | cmp - prefix
done
cat requests
