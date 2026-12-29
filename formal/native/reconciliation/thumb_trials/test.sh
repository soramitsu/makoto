#!/bin/sh
# Controlled reset traces and a synthetic three-site width patch.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/thumb_trials
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"

reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = 'invalid Thumb reset inputs'
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

plan=$here/plan.json
rows=$here/fixtures/reset.json
model=$here/fixtures/width.c.in
"$bin" observations "$plan" "$rows" >states
test "$(digest states)" = b562888ae13dc02e00db841a47123e60a08e1ecc1c97abe95b10f1e1fb22130c
sed 's/"mov"/"missing"/' "$plan" >wrong
reject observations wrong "$rows"
sed 's/0 0 0 0 0 0 1 9/0 0 0 0 0 1 9/' "$rows" >bad
reject observations "$plan" bad
sed 's/0 0 0 0 0 0 1 9/0 0 0 0 0 x 1 9/' "$rows" >bad
reject observations "$plan" bad
sed 's/0 0 0 0 0 0 1 9/0 0 0 0 0 0 1 9 9/' "$rows" >bad
reject observations "$plan" bad
printf '%s\n' '[]' >bad
reject observations "$plan" bad
reject profile "$plan" bad

source_hash=$(printf '%064d' 0)
object_hash=$(printf '%064d' 1)
trace_hash=9abd89b669a2bf25eff464459021372c94ca7b862dcf5dc331fdea05a245300f
profile() {
    printf '["%s","%s","%s"]\n' "$source_hash" "$object_hash" "$1" >hashes
    "$bin" profile "$plan" hashes >observed
    printf '{"source":"%s","object":"%s","trace":"%s","profiles":%s,"trials":14,"fields":55,"steps":176}' \
           "$source_hash" "$object_hash" "$1" "$2" >expected
    cmp observed expected
}
profile "$trace_hash" '["extended"]'
profile "$object_hash" '[]'
sed 's/0/X/' hashes >bad
reject profile "$plan" bad

"$bin" bodies "$model" >bodies.bin
test "$(digest bodies.bin)" = 560f6b7dad63dd82cd41f5594566ec6503c8bc00be0d95a836e9df371120af8b
"$bin" width "$model" >patched
test "$(digest patched)" = f81730a32ad9338111b6d6d1af91757c7921c86ad44596fbe56955598a5997eb
cat "$model" "$model" >bad
reject bodies bad
reject width bad
for edit in 's/zghz3262525/changed/' 's/zgaz33275/changed/' 's/zgaz35476/changed/'; do
    sed "$edit" "$model" >bad
    reject width bad
done
echo 'Matched 14 reset traces, 190 states, 55 fields, three width patches and their line offsets.'
