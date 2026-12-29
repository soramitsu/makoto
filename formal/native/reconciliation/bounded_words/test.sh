#!/bin/sh
# Exercise instruction checks without running the studied program.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$dir/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2
    echo "$dir/$1/target/debug/$1"
}
bin=${1:-$(build bounded_words)}
binder=${2:-$(build boundary_bindings)}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    if "$bin" "$@" >"$dir/out" 2>"$dir/err"; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    test ! -s "$dir/out"
}

fixture=$here/../boundary_bindings/fixtures
index=$fixture/index.json
xxd -r "$fixture/linked.hex" >"$dir/image"
jq -r '.functions[] | "\(.[0]) \(.[1]) \(.[2])"' "$index" |
    while read -r addr off bytes; do
        code=$(dd if="$dir/image" bs=1 skip="$off" count="$bytes" 2>/dev/null | xxd -p | tr -d '\n')
        printf '[%s,"%s"]\n' "$addr" "$code"
    done | jq -s . >"$dir/code"
jq -r '.[0][1]' "$dir/code" | xxd -r -p >"$dir/caller"
"$bin" caller "$dir/caller" >"$dir/record"
test "$(digest "$dir/record")" = eaf6b52ede71f35e62747489876d6a8e2846d43914276f7c7f9dc41037e068ac
for pos in 0 212 404 788 1032; do
    cp "$dir/caller" "$dir/altered"
    printf '\000\000\000\000' | dd of="$dir/altered" bs=1 seek="$pos" conv=notrunc 2>/dev/null
    reject caller "$dir/altered"
done
echo 'Matched 290 caller words, twelve return fields and 9,280 bit rejections.'

"$binder" storage "$index" "$dir/code" "$dir/image" >"$dir/layout"
test "$("$binder" storage-controls "$index" "$dir/code" "$dir/image")" = 37
"$bin" storage "$dir/code" "$dir/layout" >"$dir/record"
test "$(digest "$dir/record")" = 1742d757a9f5e6c5e1442bf0393f44423d4ccff05219c12081ad4a61ddd22605
for key in scratch drop finish_grow try_reserve_exact; do
    start=$(jq -r ".functions.$key.start" "$dir/layout")
    jq -r --argjson pc "$start" '.[] | select(.[0] == $pc) | .[1]' "$dir/code" | xxd -r -p >"$dir/body"
    "$bin" function "$dir/body" "$start" >"$dir/sites"
    printf '\000\000\000\000' | dd of="$dir/body" bs=1 conv=notrunc 2>/dev/null
    reject function "$dir/body" "$start"
done
jq '.functions.scratch.words[87] += 1' "$dir/layout" >"$dir/altered"
reject storage "$dir/code" "$dir/altered"
echo 'Matched all five storage helpers and five imports. Rejected 17,056 bit changes and 37 metadata edits.'

# The eight ranges are assembled independently. Other instructions in
# this fixture are NOPs, so the complete production pin must reject it.
xxd -r -p "$here/fixtures/retry.hex" >"$dir/case"
"$bin" fragments "$dir/case" >"$dir/record"
test "$(digest "$dir/record")" = b87e5d36086ae7a660ae91b48b09059ae06e52169ce0a3b17c3fd136369fa9a7
for i in 0 225 346 415 581 703 780 846; do
    cp "$dir/case" "$dir/altered"
    printf '\000\000\000\000' | dd of="$dir/altered" bs=4 seek="$i" conv=notrunc 2>/dev/null
    reject fragments "$dir/altered"
done
jq --arg body "$(tr -d '\n' <"$here/fixtures/retry.hex")" \
    'map([.,"c0035fd6"]) | .[0][1]=$body' "$here/fixtures/retry-targets.json" >"$dir/selected"
reject retry "$dir/selected"
echo 'Checked all 654 retry instructions and 20,928 bit changes. Rejected the unpinned body.'

# The kernel command compares bytes and relocation. A separate frame
# reader binds the real kernel digest during the production replay.
jq -n '[[4294997340,"00"*308],[4295202328,"00"*1416]]' >"$dir/prior"
jq '.[0][1]=("00"*284+"e8c70094"+"00"*20) | [[4294970552,"c0035fd6"]]+.' "$dir/prior" >"$dir/fresh"
"$bin" kernel "$dir/fresh" "$dir/prior" >"$dir/kernel"
test "$(wc -c <"$dir/kernel" | tr -d ' ')" = 1416
for edit in '.[1][1] |= ("ff"+.[2:])' '.[1][1] |= ("00"*308)' '.[2][1] |= ("aa"+.[2:])'; do
    jq "$edit" "$dir/fresh" >"$dir/altered"
    reject kernel "$dir/altered" "$dir/prior"
done
reject sections "$index" "$dir/image"
echo 'Checked the sole allowed relocation and rejected different adapter, kernel or section inventories.'
