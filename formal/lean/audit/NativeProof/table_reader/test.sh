#!/bin/sh
# Compare exact bytes from the original readers on the pinned translation.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ "$#" -ne 1 ]; then
    echo "usage: $0 path/to/process.c" >&2
    exit 2
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/table-reader.XXXXXXXX")
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1" "$tmp/process.c"
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
reader=./target/debug/table_reader
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
project() {
    "$reader" "$1" "$2" "$here/$3.c.in" "$here/$3.json" "$4"
}
refuse() {
    rc=0
    "$reader" "$@" > out 2> err || rc=$?
    test "$rc" -eq 1
    test ! -s out
    grep -qx 'invalid C projection or control' err
}
while read -r name sha; do
    template="$here/../$name.lean.inc"
    project render process.c "$name" "$template" > "$name.lean"
    matches "$name.lean" "$sha"
    "$reader" omissions process.c "$here/$name.c.in" "$here/$name.json" >> counts
    printf '\n' >> counts
    cat "$template" "$template" > repeated
    refuse render process.c "$here/$name.c.in" "$here/$name.json" repeated
    # Even an otherwise irrelevant change must prevent rendering.
    { cat process.c; printf '\n'; } > changed
    refuse render changed "$here/$name.c.in" "$here/$name.json" "$template"
    # A duplicate declaration or definition must fail before the digest.
    sed -n '1p' "$here/$name.c.in" > duplicate
    cat process.c >> duplicate
    refuse project duplicate "$here/$name.c.in" "$here/$name.json"
done <<'HASHES'
FreshC 71583faf4279097eb1d68dc4f230411843c2c0248c6a2d6cf97136d29fbf9269
AppendC 71e67581fef533c2cda906aff7a80bcd4655283596c84e2f80f727b9495eb8f4
GrowC fe6273b869d34f5d7f6bc6b98d2d04de95b5b3221aa59f029354e0257f1cf313
SearchC a5f87f3e14df537bebbe238995b53dbee1c52f134804b5bb3f728900e71dc1e6
EraseMove a9323f22717d964bfefeb77c7197a59021e9174e81d61d3db6e4eb08cb384329
ReplaceC cbf24cf0c5f80801ddae74d78f74087f0acd19ce54eec405ecac8b7efad73c4e
DropC d60d4e7155e01113badfbed5aab6b63de979ddc21a86d0cb4d0a3019b950124f
PayloadC c4bc7b1383bd94709884f51b5da6afd03ad503a9c1ea352edde32a8685f74a07
HASHES
# DropC and PayloadC exercise the same three lines in mk_heap_free.
jq -se 'length == 8 and (add | length == 25 and ([.[]] | add) == 247)' counts >/dev/null
for name in AppendC EraseMove FreshC; do
    cat process.c "$here/$name.abi.c" | cc -std=c11 -x c -fsyntax-only -
done

"$reader" search process.c "$here/SearchC.c.in" "$here/SearchC.json" > variants.h
matches variants.h 01416d2c4cf7d870ce694ff40c65538939a8470b4ef1095a922bed971c8a5bb5
project drop process.c DropC "$here/../drop_observe.c" > combined
matches combined 21d316ba712e333c1950064392401e2f98e4e970ad78221e78e91a8dcc6f4ca0
jq '.edits[0][0] = "retained"' "$here/DropC.json" > duplicate.json
refuse drop process.c "$here/DropC.c.in" duplicate.json "$here/../drop_observe.c"
head -n 10 combined > expected
tail -n +12 combined > drop.c
cp "$here/../search_observe.c" .
for file in drop search_observe; do
    cc -std=c11 -O2 -Wall -Wextra -Werror "$file.c" -o "$file"
    "./$file" > out 2> err
    test ! -s err
    if [ "$file" = drop ]; then cmp expected out; else test ! -s out; fi
done

# Vary a repeated operand, then try an uninitialized read and an escaped
# block local. Each edit reaches the C parser without release pinning.
sed 's/2 > want/1 > want/' process.c > pair
refuse project pair "$here/GrowC.c.in" "$here/GrowC.json"
for change in 's/v4 = previous;/v4 = v5;/' 's/v5 = v4;/v5 = previous;/'; do
    sed "$change" process.c > descriptor
    refuse project descriptor "$here/ReplaceC.c.in" "$here/ReplaceC.json"
done
project variant process.c PayloadC wrongSize > changed
"$reader" project changed "$here/PayloadC.c.in" "$here/PayloadC.json" > altered
printf '⟨1, .capacity, false, true⟩' | cmp - altered
refuse render changed "$here/PayloadC.c.in" "$here/PayloadC.json" "$here/../PayloadC.lean.inc"
# Both public callers are decoded before digest checking. Of the 73
# lines omitted, only two drops and the descriptor store may still parse.
project render process.c DispatchC "$here/../DispatchC.lean.inc" > DispatchC.lean
matches DispatchC.lean 3d93b998a2fb073eb127736be1ec7169bb744aec02065b018a922e3fb151e0e9
"$reader" omissions process.c "$here/DispatchC.c.in" "$here/DispatchC.json" > dispatch_counts
jq -e '.mk_fn22 == 41 and .mk_fn24 == 32 and (.changed | map(.[1])) == [1059,1152,1157]' dispatch_counts >/dev/null
for change in 's/v11 = v10;/v11 = v20;/' 's/v8 = (v6).value;/v8 = (v5).value;/' 's/v13 = previous;/v13 = v14;/'; do
    sed "$change" process.c > changed
    refuse insert changed "$here/DispatchC.c.in" "$here/DispatchC.json"
done
jq '.cases[1] = .cases[0]' "$here/DispatchC.json" > duplicate.json
refuse dispatch process.c "$here/DispatchC.c.in" duplicate.json "$here/../dispatch_observe.c"
project dispatch process.c DispatchC "$here/../dispatch_observe.c" > combined
head -n 16 combined > expected
tail -n +18 combined > dispatch.c
matches expected e6c76b0d93453b89637c11b25c1c65e9f5d81be4094295d1de678db7cda81a8a
matches dispatch.c 61b3a3e29c2bdf4bdbca99b0cfbaf991729d94d431add1577d00337c1b2d9159
cc -std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-variable dispatch.c -o dispatch
./dispatch > out 2> err
test ! -s err
cmp expected out
echo 'Matched nine Lean inputs, 320 unique line omissions and three compiled observers.'
