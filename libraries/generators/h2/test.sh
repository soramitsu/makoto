#!/bin/sh
# Exercise a built HTTP/2 table generator against the checked-in package.
set -eu
if [ "$#" -ne 2 ]; then
    echo "usage: $0 GENERATOR H2_PACKAGE" >&2
    exit 2
fi
export LC_ALL=C
program=$1
package=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-h2.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
begin='// BEGIN GENERATED TABLES (generators/h2)'
end='// END GENERATED TABLES'
# The digests are of the tables that the retired Python generator wrote.
check() {
    mode=$1
    source=$package/src/$2.mkt
    dir=$work/$mode
    mkdir "$dir"
    awk -v b="$begin" -v e="$end" '$0 == e { on = 0 } on { print } $0 == b { on = 1 }' "$source" > "$dir/tables"
    test "$(digest < "$dir/tables")" = "$3"
    cp "$source" "$dir/same.in"
    awk -v b="$begin" -v e="$end" '$0 == e { on = 0 } !on { print } $0 == b { on = 1 }' "$source" > "$dir/blank.in"
    awk -v b="$begin" -v e="$end" '$0 == e { on = 0 } on { gsub("28", "27") } { print } $0 == b { on = 1 }' \
        "$source" > "$dir/damaged.in"
    if cmp -s "$source" "$dir/damaged.in"; then exit 1; fi
    grep -vFx -- "$begin" "$source" > "$dir/no-begin.bad"
    grep -vFx -- "$end" "$source" > "$dir/no-end.bad"
    { cat "$source"; printf '%s\n' "$begin"; } > "$dir/twice.bad"
    awk -v b="$begin" -v e="$end" '$0 == b { print e; next } $0 == e { print b; next } { print }' \
        "$source" > "$dir/reversed.bad"
    for file in "$dir"/*.in "$dir"/*.bad; do
        result=0
        "$program" "$mode" < "$file" > "$file.out" 2> "$file.err" || result=$?
        case $file in
            *.in) test "$result" = 0 && cmp "$source" "$file.out" && test ! -s "$file.err" ;;
            *) test "$result" = 1 && test ! -s "$file.out" && grep -q '^Expected ' "$file.err" ;;
        esac || { echo "failed: $mode ${file##*/}" >&2; exit 1; }
    done
}
usage() {
    result=0
    "$program" "$@" < /dev/null > "$work/out" 2> "$work/err" || result=$?
    test "$result" = 2
    test ! -s "$work/out"
    grep -q '^usage: ' "$work/err"
}
check huffman huffman 5c6fe702ec038223af4c2ba8c522a677d5f9d80690f68103264926ef1bbdc0d0 &
huffman=$!
check static hpack 9af98333423f3fbc3f59e09597d8f5a19c1d8d3b8caed2bef3bd3b5263fe217a &
static=$!
wait "$huffman"
wait "$static"
usage
usage tables
usage huffmans
usage huffman static
echo "HTTP/2 generator reproduced both table sets and refused eight malformed sources and four argument lists."
