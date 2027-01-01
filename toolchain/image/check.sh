#!/bin/sh
# Check the Core image reader, writer and generated names.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-image.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
build() {
    sh toolchain/build-tool.sh "$compiler" "$1" "$2" --std "$std" -- toolchain/core/wire \
        toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image
}
build toolchain/image/ids.mkt "$tmp/ids" & ids=$!
build toolchain/image/main.mkt "$tmp/image"
wait "$ids"
"$tmp/ids" > "$tmp/core_ids.mkt"
cmp toolchain/image/core_ids.mkt "$tmp/core_ids.mkt"

golden=crates/makoto-core/tests/golden
count=0
while read -r name digest; do
    test "$("$tmp/image" check Program "$golden/$name.core.json")" = "$digest" || {
        echo "check.sh: $name does not match its stored digest" >&2; exit 1; }
    count=$((count+1))
done < "$golden/digests.txt"
test "$count" = 8

# A missing, misplaced, unknown or out-of-range field is refused, and so is
# a program with extra whitespace.
refuse() {
    printf '%s\n' "$1" > "$tmp/bad.json"
    if "$tmp/image" check Program "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then
        echo "check.sh: accepted $1" >&2; exit 1; fi
    test ! -s "$tmp/out"
    test "$(cat "$tmp/err" | head -1)" = "image: refused"
}
tail='"examples":[],"files":[],"fns":[],"lemmas":[],"package":"x","spec_fns":[],"types":[]'
refuse '{"consts":[]}'
refuse '[]'
refuse "{\"consts\":[],\"entry\":null,$tail,\"zz\":1}"
refuse "{\"entry\":null,\"consts\":[],$tail}"
refuse "{\"consts\":[],\"entry\":4294967296,$tail}"
refuse "{\"consts\":[], \"entry\":null,$tail}"
printf '%s\n' "{\"consts\":[],\"entry\":null,$tail}" > "$tmp/ok.json"
"$tmp/image" check Program "$tmp/ok.json" > "$tmp/out"
printf '%s\n' '{"Variant":[2,1,[]]}' > "$tmp/term"
test "$("$tmp/image" encode SpecKind "$tmp/term")" = '{"Variant":[2,1]}'
# No nesting is too deep for the reader or the writer. The text has 100,000
# levels, and the reference stops between 6,000 and 11,000.
awk 'BEGIN {
    for (i = 0; i < 100000; i++) printf "{\"Slice\":"
    printf "\"Unit\""
    for (i = 0; i < 100000; i++) printf "}"
    print ""
}' > "$tmp/deep.json"
"$tmp/image" encode Ty "$tmp/deep.json" > "$tmp/out"
cmp "$tmp/deep.json" "$tmp/out"
sed 's/}$//' "$tmp/deep.json" > "$tmp/open.json"
if "$tmp/image" encode Ty "$tmp/open.json" > "$tmp/out" 2> "$tmp/err"; then
    echo "check.sh: accepted a value without its last brace" >&2; exit 1; fi
test ! -s "$tmp/out"
test "$(head -1 "$tmp/err")" = "image: refused"
# White space may stand between tokens and nowhere else.
printf ' [ {"Seq" :\n"MathInt"} ,\t7 ] \n' > "$tmp/wide.json"
test "$("$tmp/image" encode ArrayTy "$tmp/wide.json")" = '[{"Seq":"MathInt"},7]'
for text in '["MathInt",7 7]' '["MathInt",07]' '["MathInt",7,]' '["MathInt",7],' '["MathInt","7"]' '[,"MathInt",7]' \
    '["MathInt"7]' '{"MathInt":7}' '["MathInt",7}' '["Math Int",7]' '["MathInt"]' '["MathInt",7,7]'; do
    printf '%s\n' "$text" > "$tmp/bad.json"
    if "$tmp/image" encode ArrayTy "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then echo "check.sh: accepted $text" >&2; exit 1; fi
    test ! -s "$tmp/out"
    test "$(head -1 "$tmp/err")" = "image: refused"
done
echo "Core image: 8 stored programs, 19 refusals, 1 omitted default, 100,000 levels"
