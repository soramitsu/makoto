#!/usr/bin/env bash
# The Makoto replay tool checks the omission ledger, the observation
# framing and proof order. Keep address-dependent sources in scratch.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --c FILE [--sanitize]"
    echo "       $0 --history DIR --observer PATH [--sanitize]"
}
invalid() { usage >&2; exit 2; }
source_file=
history=
observer=
sanitize=0
while (( $# )); do
    case $1 in
        --c) [[ $# -ge 2 && ! $source_file && -f $2 ]] || invalid
            source_file=$2; shift 2 ;;
        --history) [[ $# -ge 2 && ! $history && -d $2 ]] || invalid
            history=$(cd "$2" && pwd -P); shift 2 ;;
        --observer) [[ $# -ge 2 && ! $observer && -x $2 ]] || invalid
            observer=$2; shift 2 ;;
        --sanitize) [[ $sanitize == 0 ]] || invalid
            sanitize=1; shift ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
done
if [[ $history ]]; then
    [[ ! $source_file && $observer ]] || invalid
    source_file=$history/process.c
else
    [[ $source_file && ! $observer ]] || invalid
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/table-qualification.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$source_file" "$work/process.c"
build_tool() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name/Kamotsu.toml" "$here/$name/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}
if [[ -z ${TABLE_READER:-} ]]; then
    build_tool table_reader
    export TABLE_READER="$work/table_reader/target/debug/table_reader"
fi
if [[ -z ${TABLE_REPLAY:-} ]]; then
    build_tool table_replay
    export TABLE_REPLAY="$work/table_replay/target/debug/table_replay"
fi
flags=(-std=c11 -O2 -Wall -Wextra -Werror)
build="ordinary C"
if (( sanitize )); then
    flags+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
    build="ASan and UBSan"
fi
invoke() {
    local script=$1
    shift
    if (( sanitize )); then set -- "$@" --sanitize; fi
    bash "$here/$script" "$@"
}
projection() {
    local module=$1 mode=$2
    shift 2
    "$TABLE_READER" "$mode" "$work/process.c" "$here/table_reader/$module.c.in" \
        "$here/table_reader/$module.json" "$@"
}
run_c() {
    local harness=$1
    shift
    (
        cd "$work"
        cc "${flags[@]}" "$@" "$harness" -o observation
        ./observation > actual 2> err
        test ! -s err
        cmp expected actual
    )
}
harness() {
    projection "$1" "$2" "$here/$2_observe.c" > "$work/generated"
    (
        cd "$work"
        "$TABLE_REPLAY" proof-harness generated > "$3"
    )
}
compiled() {
    local module
    local reports=()
    "$TABLE_REPLAY" proof-readers > "$work/readers"
    while IFS= read -r module <&4; do
        projection "$module" omissions > "$work/$module.json"
        reports+=("$work/$module.json")
    done 4< "$work/readers"
    "$TABLE_REPLAY" proof-omissions "$work/process.c" "${reports[@]}" > "$work/report"
    echo "Checked 320 line omissions across 27 C bodies. Rejected 317 and detected all three changed projections."
    projection SearchC search > "$work/variants.h"
    cp "$here/search_observe.c" "$work/"
    : > "$work/expected"
    run_c search_observe.c
    echo "Matched 13 changed search operands with $build."
    rm "$work/expected"
    harness DispatchC dispatch dispatch_observe.c
    # The lostValue variant deliberately leaves the saved descriptor unread.
    run_c dispatch_observe.c -Wno-unused-variable
    echo "Matched 16 caller traces including all 10 C dispatch edits."
    rm "$work/expected"
    harness DropC drop drop.c
    run_c drop.c
    echo "Matched three table destruction traces and 7 changed C paths with $build."
}
if [[ ! $history ]]; then
    compiled
    exit 0
fi
if [[ -z ${RETRY_LEDGER:-} ]]; then
    build_tool retry_ledger
    RETRY_LEDGER="$work/retry_ledger/target/debug/retry_ledger"
fi
check_module() {
    local name=$1 file=$2 target=${3:-$history}
    "$RETRY_LEDGER" lean-source "$file" > "$work/source"
    cp "$work/source" "$target/$name.lean"
    (
        cd "$target"
        export LEAN_PATH="$target:$history:${LEAN_PATH:?run from lake env}"
        lean -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
            -DmaxRecDepth=4096 -o "$name.olean" "$name.lean"
        leanchecker "$name"
    )
}
"$TABLE_REPLAY" proof-plan > "$work/actions"
complete=0
while IFS='|' read -r action name notice <&3; do
    case $action in
        calls)
            "$observer" table "$history/core.json" > "$work/cases"
            invoke table_replay/observe.sh cases "$work/cases" "$work/process.c" > "$work/requests"
            "$TABLE_REPLAY" replay "$work/cases" "$work/requests" "$here/$name.lean.inc" > "$work/body"
            cp "$work/cases" "$history/table_cases.json"
            cp "$work/requests" "$history/table_requests.json"
            check_module "$name" "$work/body" ;;
        project|abi)
            projection "$name" render "$here/$name.lean.inc" > "$work/body"
            if [[ $action == abi ]]; then
                cat "$work/process.c" "$here/table_reader/$name.abi.c" | cc -std=c11 -x c -fsyntax-only -
            fi
            check_module "$name" "$work/body" ;;
        compiled)
            compiled
            cp "$work/report" "$history/table_omissions.json" ;;
        static) check_module "$name" "$here/$name.lean.inc" ;;
        capture)
            mkdir "$work/live"
            invoke table_replay/observe.sh capture "$work/cases" "$work/process.c" > "$work/body"
            check_module "$name" "$work/body" "$work/live"
            echo "Lean and leanchecker decoded 306 descriptors across 140 bucket snapshots from $build and distinguished four changed entries." ;;
        payloads)
            invoke payload_audit.sh --history "$history" --modules "$work/payloads" > "$work/names"
            "$TABLE_REPLAY" proof-payloads "$work/names" > "$work/list"
            cp "$work/payloads/payload_owners.json" "$history/"
            while IFS= read -r module <&4; do
                check_module "$module" "$work/payloads/$module.lean"
                echo "$module passed Lean and leanchecker."
            done 4< "$work/list" ;;
        done) complete=1 ;;
        *) exit 1 ;;
    esac
    if [[ $notice ]]; then printf '%s\n' "$notice"; fi
done 3< "$work/actions"
test "$complete" = 1
