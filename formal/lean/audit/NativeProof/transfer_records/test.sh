#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/transfer_records.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${TRANSFER_RECORDS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    TRANSFER_RECORDS=$work/target/debug/transfer_records
fi
reject() {
    local rc=0 reason=$1
    shift
    "$TRANSFER_RECORDS" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

# Preserve every bit of a descriptor, including the high capacity word.
cat >"$work/input" <<'WIRE'
S 1 1
T 1 1 2 384 24 000000000000000000000000000000000100000000000000 768 ffffffffffffffffffffffffffffffffffffffffffffffff
T 2 2 4 432 0 - 384 -
F 3 1 0 384 48 8
WIRE
"$TRANSFER_RECORDS" records "$work/input" >"$work/out"
printf '%s' '[["S",1,1],["T",1,1,2,384,24,768,[340282366920938463463374607431768211456],[6277101735386680763835789423207666416102355444464034512895]],["T",2,2,4,432,0,384,[],[]],["F",3,1,0,384,48,8]]' >"$work/expected"
cmp "$work/expected" "$work/out"
for number in 01 -1 18446744073709551616; do
    printf 'S 1 %s\n' "$number" >"$work/bad"
    reject 'malformed transfer operand' records "$work/bad"
done
printf 'F 1 2 3\n' >"$work/bad"
reject 'malformed transfer record' records "$work/bad"
for bytes in '0 00' '1 00' '24 ff' '24 FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF'; do
    printf 'T 1 1 1 384 %s 768 -\n' "$bytes" >"$work/bad"
    reject 'malformed transfer bytes' records "$work/bad"
done
"$TRANSFER_RECORDS" dispatch "$here/../table_cases.c" >"$work/driver"
printf '%s\n' "f186d7abb60d3e416a719276c5359282996c7e7b4010ddcfb73618a703c87af9  $work/driver" | shasum -a 256 -c -
reject 'review transfer test harness' dispatch "$work/input"
reject 'missing or ambiguous transfer site' insert "$work/input" "$here/anchors.json"
if [[ $# == 1 ]]; then
    if [[ -z ${PLAIN_SEARCH:-} ]]; then
        mkdir "$work/plain"
        cp -R "$here/../plain_search/"{Kamotsu.toml,src} "$work/plain/"
        "${KAMOTSU:-kamotsu}" --package "$work/plain" build >&2
        PLAIN_SEARCH=$work/plain/target/debug/plain_search
    fi
    "$PLAIN_SEARCH" insert "$1/process.c" "$here/../plain_search/anchors.tsv" >"$work/search"
    "$TRANSFER_RECORDS" insert "$work/search" "$here/anchors.json" >"$work/observed"
    "$TRANSFER_RECORDS" controls "$work/observed" "$1/table_cases.json" >"$work/changed"
    printf '%s\n' \
        "4c52c4df97296f311f55b539289336e696d5d1523b021c71ed26354f27f33d59  $work/observed" \
        "fa6a28b13966169c83115a83856f7bd3ab8eb92f1e48febc86d109bce4ed3635  $work/changed" |
        shasum -a 256 -c -
    reject 'duplicate transfer instrumentation' insert "$work/observed" "$here/anchors.json"
    reject 'missing tail control capacity' controls "$work/observed" "$work/input"
fi
echo 'Checked transfer encoding, control dispatch and malformed operands.'
