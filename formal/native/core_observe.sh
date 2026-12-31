#!/bin/sh
# Print the terms which the independent Core and ARM64 evaluators compute
# for linked routines. core_observer evaluates. This script selects the
# code and passes the reports on. The callers own every projection and proof.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: core_observe.sh terms IMAGE CORE IDS'
    echo '       core_observe.sh frame primitive IMAGE CORE SELECTION'
    echo '       core_observe.sh frame header-store|frame-store IMAGE CORE'
    echo '       core_observe.sh frame word IMAGE CORE CODE'
    echo '       core_observe.sh scalars progress|stores IMAGE CORE ROWS DIR'
    echo '       core_observe.sh code frame|progress|scalar CORE IMAGE CHANGED ID'
    echo '       core_observe.sh initializer DIR'
}
bad() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
case "${1:-}:$#" in
    -h:*|--help:*) usage; exit 0 ;;
    terms:4|scalars:6|code:6|initializer:2) ;;
    frame:*)
        case "${2:-}:$#" in
            primitive:5|word:5|header-store:4|frame-store:4) ;;
            *) bad ;;
        esac ;;
    *) bad ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/core-observe.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
observer=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}

# inputs IMAGE CORE: work on one copy of both files.
inputs() {
    cp "$1" "$work/image"
    cp "$2" "$work/core"
    "$reader" ranges "$work/image" "$work/core" >"$work/ranges"
}

# reported COMMAND...: a report is never empty. The callers below would
# read an empty file as null or as no rows.
reported() {
    "$@" >"$work/report"
    [ -s "$work/report" ] || fail 'empty observation'
    cat "$work/report"
}

# observe KIND IDS [ADDRESS CODE]
observe() {
    kind=$1
    printf '%s\n' "$2" >"$work/ids"
    shift 2
    reported "$observer" "$kind" "$work/core" "$work/image" "$work/ranges" "$work/ids" "$@"
}

# The functions of the linked table with this qualified name.
entry() {
    jq -c --arg name "$1" '[.fns|to_entries[]|select(.value.name.module+"::"+.value.name.name==$name)|.key]' "$work/core" |
        jq -ce 'select(length==1)' || fail "missing or ambiguous Core function $1"
}

address() { jq -ce --argjson id "$1" '.[]|select(.[0]==$id)|.[1]' "$work/ranges"; }

# cut FILE START END
cut_code() { head -c "$3" "$1" | tail -c "$(($3-$2))"; }

case $1 in
    terms)
        inputs "$2" "$3"
        ids=$(jq -ce . "$4")
        observe claim "$ids" ;;
    frame)
        mode=$2
        inputs "$3" "$4"
        case $mode in
            primitive)
                ids=$(jq -ce 'map(.[0])' "$5")
                observe primitive "$ids" ;;
            header-store|frame-store)
                id=$(entry frame::write_word)
                observe "${mode%-store}-word" "$id" >"$work/one"
                jq -cj '.[0]' "$work/one" ;;
            word)
                id=$(entry frame::write_word)
                at=$(address "$(printf '%s' "$id" | jq '.[0]')")
                size=$(jq -ce --argjson at "$at" 'first(.[]|select(.[1]==$at)|.[3])' "$work/ranges")
                [ "$(wc -c <"$5")" -eq "$size" ] || fail 'different word observation length'
                observe header-word "$id" >"$work/header"
                observe frame-word "$id" >"$work/frame"
                observe frame-word "$id" "$at" "$5" >"$work/changed"
                jq -cjs 'add' "$work/header" "$work/frame" "$work/changed" ;;
        esac ;;
    scalars)
        mode=$2
        case $mode in progress|stores) ;; *) fail 'unknown scalar observation' ;; esac
        inputs "$3" "$4"
        out=$6
        if [ "$mode" = stores ]; then
            slots=${MAKOTO_SLOT_STACK:-$(literal_build release/slot_stack)}
        else
            reported "$observer" entries "$work/core" "$work/image" "$work/ranges" >"$work/entries"
        fi
        # trace ID ADDRESS CODE NAME
        trace() {
            observe "$mode" "[$1]" "$2" "$3" >"$work/trace"
            if [ "$mode" = stores ]; then
                printf '%s' "$2" >"$work/address"
                reported "$slots" scalar-stores "$work/address" "$3" >"$work/extra"
                jq -cjS --slurpfile indirect "$work/extra" '.[0]+{indirect:$indirect[0]}' "$work/trace"
            else
                jq -cjS --argjson id "$1" --slurpfile entries "$work/entries" '.[0]+{bound:null,witness:null,
                    callees:[$entries[0][]|select(.[0]==$id)|.[3][]]}' "$work/trace"
            fi
        }
        jq -er '.[]|[.[1],.[2],.[3],.[4]]|@tsv' "$5" >"$work/plan"
        while read -r id at start end; do
            cut_code "$work/image" "$start" "$end" >"$work/code"
            trace "$id" "$at" "$work/code" >"$out/$id"
            if [ "$mode" = stores ] && [ -f "$out/$id.changed" ]; then
                trace "$id" "$at" "$out/$id.changed" >"$out/$id.control"
            fi
        done <"$work/plan" ;;
    code)
        case $2 in frame) kind=primitive ;; progress|scalar) kind=$2 ;; *) fail 'unknown symbolic observation' ;; esac
        inputs "$4" "$3"
        id=$6
        at=$(address "$id") || fail "missing entry $id"
        "$reader" index "$5" >"$work/index"
        range=$(jq -r --argjson at "$at" 'last(.functions[]|select(.[0]==$at)|"found "+(.[1:]|@tsv))' "$work/index")
        [ -n "$range" ] || fail 'address is not a function start'
        # shellcheck disable=SC2086
        set -- $range "$5"
        [ "$#" = 4 ] || fail 'data-in-code or unmapped bytes in selected function'
        cut_code "$4" "$2" "$(($2+$3))" >"$work/code"
        observe "$kind" "[$id]" >"$work/one"
        observe "$kind" "[$id]" "$at" "$work/code" >"$work/two"
        jq -cjs 'add' "$work/one" "$work/two" ;;
    initializer)
        jobs=$2
        inputs "$jobs/inputs/image" "$jobs/inputs/core"
        id=$(jq -e '.[0]' "$jobs/ids")
        linked=$(jq -e '.[1]' "$jobs/ids")
        jq -r --argjson a "$id" --argjson b "$linked" '. as $rows|[$a,$b][] as $id|
            $rows[]|select(.[0]==$id)|[.[2],.[2]+.[3]]|@tsv' "$work/ranges" >"$work/plan"
        for name in code child; do
            read -r start end || fail 'inconsistent projection ranges'
            cut_code "$work/image" "$start" "$end" | cmp -s - "$jobs/$name" || fail 'inconsistent projection ranges'
        done <"$work/plan"
        at=$(address "$id")
        observe initializer "[$id]" >"$work/one"
        jq -cjS '.[0]' "$work/one" >"$jobs/initializer-0"
        count=$(jq length "$jobs/cases")
        i=0
        while [ "$i" -lt "$count" ]; do
            jq -r --argjson i "$i" '.[$i][1]|map(if .<0 or .>255 then error("byte") else . end)|
                map([(./16|floor),.%16]|map("0123456789abcdef"[.:.+1])|join(""))|join("")' "$jobs/cases" >"$work/digits"
            xxd -r -p "$work/digits" >"$work/code"
            i=$((i+1))
            observe initializer "[$id]" "$at" "$work/code" >"$work/one"
            jq -cjS '.[0]' "$work/one" >"$jobs/initializer-$i"
        done ;;
esac
finished=yes
