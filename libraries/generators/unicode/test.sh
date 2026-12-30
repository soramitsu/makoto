#!/bin/sh
# Exercise a built Unicode table generator against the checked-in package.
set -eu
if [ "$#" -ne 3 ]; then
    echo "usage: $0 GENERATOR SERDE_URLENCODED_PACKAGE UNICODE_DATA" >&2
    exit 2
fi
export LC_ALL=C
program=$1
source=$2/src/ue_tables.mkt
data=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-unicode.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
begin='// BEGIN GENERATED TABLES (generators/unicode)'
end='// END GENERATED TABLES'
# The digest is of the tables that the retired Python generator wrote.
awk -v b="$begin" -v e="$end" '$0 == e { on = 0 } on { print } $0 == b { on = 1 }' "$source" > "$work/tables"
test "$(digest < "$work/tables")" = 118bf3d143dc47b09e9fdd842a4bf4f7a6dda3b9ee95ddf41b3afdc35e5cbcaa
cp "$source" "$work/same.in"
awk -v b="$begin" -v e="$end" '$0 == e { on = 0 } !on { print } $0 == b { on = 1 }' "$source" > "$work/blank.in"
awk -v b="$begin" -v e="$end" '$0 == e { on = 0 } on { gsub("28", "27") } { print } $0 == b { on = 1 }' \
    "$source" > "$work/damaged.in"
if cmp -s "$source" "$work/damaged.in"; then exit 1; fi
grep -vFx -- "$begin" "$source" > "$work/no-begin.bad"
grep -vFx -- "$end" "$source" > "$work/no-end.bad"
{ cat "$source"; printf '%s\n' "$begin"; } > "$work/twice.bad"
awk -v b="$begin" -v e="$end" '$0 == b { print e; next } $0 == e { print b; next } { print }' \
    "$source" > "$work/reversed.bad"
: > "$work/empty.bad"
{ cat "$source"; awk 'BEGIN { for (i = 0; i < 4096; i++) printf "%064d", 0 }'; } > "$work/long.bad"

run() {
    result=0
    input=$1
    shift
    "$program" "$@" < "$input" > "$work/out" 2> "$work/err" || result=$?
}
fail() { echo "failed: $1" >&2; exit 1; }
refused() {
    test "$result" = "$1" && test ! -s "$work/out" && grep -q "^$2" "$work/err" || fail "$3"
}
characters=$data/UnicodeData.txt
core=$data/DerivedCoreProperties.txt
list=$data/PropList.txt
special=$data/SpecialCasing.txt
for file in "$work"/*.in; do
    run "$file" "$characters" "$core" "$list" "$special"
    test "$result" = 0 && cmp "$source" "$work/out" && test ! -s "$work/err" || fail "${file##*/}"
done
for file in "$work"/*.bad; do
    run "$file" "$characters" "$core" "$list" "$special"
    refused 1 'Expected ' "${file##*/}"
done
# Change one digit of each data file, then leave out the last line.
for name in UnicodeData DerivedCoreProperties PropList SpecialCasing; do
    awk '!done && /^[0-9A-F]/ { done = 1; sub("0", "1") } { print }' "$data/$name.txt" > "$work/changed"
    sed '$d' "$data/$name.txt" > "$work/short"
    for other in "$work/changed" "$work/short" "$work/missing" "$work" ''; do
        set -- "$characters" "$core" "$list" "$special"
        case $name in
            UnicodeData) set -- "$other" "$2" "$3" "$4" ;;
            DerivedCoreProperties) set -- "$1" "$other" "$3" "$4" ;;
            PropList) set -- "$1" "$2" "$other" "$4" ;;
            *) set -- "$1" "$2" "$3" "$other" ;;
        esac
        run "$source" "$@"
        refused 1 'Expected ' "$name from ${other##*/}"
    done
done
run "$source" "$characters" "$list" "$core" "$special"
refused 1 'Expected ' 'files out of order'
run "$source"
refused 2 'usage: ' 'no arguments'
run "$source" "$characters" "$core" "$list"
refused 2 'usage: ' 'three arguments'
run "$source" "$characters" "$core" "$list" "$special" "$special"
refused 2 'usage: ' 'five arguments'
echo "Unicode generator reproduced the tables and refused six sources, 21 sets of data files and three argument lists."
