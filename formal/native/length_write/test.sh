#!/bin/sh
# Exercise the linked selection from a checked build, including an
# unsampled equality whose proof must fail after the trace succeeds.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
build() {
    mkdir "$tmp/$1"
    cp -R "$2/Kamotsu.toml" "$2/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
bin=${1:-$(build length_write "$here")}
fields=${2:-$(build field_trace "$here/../release/field_trace")}
reject() {
    if "$bin" "$@" > "$tmp/result" 2> "$tmp/log"; then
        echo "Accepted altered writer $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s "$tmp/result"
    grep -Fxq 'invalid checked prefix writer' "$tmp/log"
}
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
fixture=$here/fixture.json
model=$here/../LengthWrite.lean.inc
words=$here/../release/controls/word_cases.json
"$fields" widths > "$tmp/widths"
"$bin" bind "$fixture" | jq -e '."payload::put_prefix" == 134 and ."text::copy" == 156' >/dev/null
mkdir "$tmp/proof" "$tmp/boundary"
proof=$tmp/proof/LengthWriteCandidate.lean
boundary=$tmp/boundary/LengthWriteCandidate.lean
"$bin" linked "$fixture" "$tmp/widths" "$model" > "$tmp/packet"
head -n 1 "$tmp/packet" | jq -e '. == {"payload::put_prefix":57,"payload::write_length":12,
    "payload::write_count":12,"payload::length_size":11,"payload::prefix_width":11,
    "payload::varint_width":11,"text::write":64}' >/dev/null
tail -n +2 "$tmp/packet" > "$proof"
test "$(digest "$proof")" = 8f395dcb719648f9192042353daad7617c65b3b8227dae4e18a7ca3a7c1889f1
for edit in '.digest="changed"' 'del(.entries["payload::write_count"])' \
            '.entries["text::copy"].base+=4' '.entries["payload::put_prefix"].base+=4'; do
    jq -c "$edit" "$fixture" > "$tmp/edited"
    reject linked "$tmp/edited" "$tmp/widths" "$model"
done
echo 'Matched 178 reached words and proof source. Rejected four Core and target edits.'

test "$(jq '.length_write|length' "$words")" = 19
jq -r '.length_write[] | [.caller,.offset/4,.mask] | @tsv' "$words" > "$tmp/edits"
index=0
while read -r name pc mask; do
    word=$(jq -r --arg n "$name" --argjson p "$pc" '.entries[$n].code[$p]' "$fixture")
    jq -c --arg n "$name" --argjson p "$pc" --argjson w "$((word ^ mask))" \
        '.entries[$n].code[$p]=$w' "$fixture" > "$tmp/edited"
    if [ "$index" = 18 ]; then
        jq -c '.entries["payload::put_prefix"] + {label:"boundary"}' "$tmp/edited" > "$tmp/entry"
        "$bin" trace "$tmp/entry" "$tmp/widths" > "$tmp/trace"
        jq -c '.[1]' "$tmp/trace" > "$tmp/lemmas"
        "$bin" prove "$tmp/lemmas" "$model" > "$boundary"
        test "$(digest "$boundary")" = 1115dd2b78b7c17bf00778c868938a3a90fe5b7a0ac41021f2a0633fcdf33ce8
    else
        reject linked "$tmp/edited" "$tmp/widths" "$model"
    fi
    index=$((index+1))
done < "$tmp/edits"
test "$index" = 19
echo 'Rejected 18 reached edits. Matched the unsampled equality proof source.'
if [ "${LENGTH_CHECK_LEAN:-0}" = 1 ]; then
    cd "$here/../../lean"
    export LEAN_PATH="$tmp/proof:$PWD/.lake/build/lib/lean"
    lake env lean -DwarningAsError=true -R "$tmp/proof" -o "$tmp/proof/LengthWriteCandidate.olean" "$proof"
    lake env leanchecker LengthWriteCandidate
    export LEAN_PATH="$tmp/boundary:$PWD/.lake/build/lib/lean"
    if lake env lean -DwarningAsError=true -R "$tmp/boundary" "$boundary" > "$tmp/lean-log" 2>&1; then
        echo 'Accepted an invalid universal bound' >&2
        exit 1
    fi
    grep -Fq 'omega could not prove' "$tmp/lean-log"
    echo 'Checked the width and capacity theorems. Lean rejected the altered equality.'
fi
