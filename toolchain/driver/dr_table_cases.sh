#!/bin/sh
# Compare the tables of small packages with the stored answers of kamotsu.
# usage: dr_table_cases.sh PROGRAM [CASES]   (default dr_table_cases.txt)
# A package is reviewed, and the digest of what a reviewer would sign must be
# the stored one. The table itself must have the stored parts.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
program=$1
cases=${2:-$here/dr_table_cases.txt}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/table-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "dr_table_cases.sh: $*" >&2; exit 1; }
sha() { if command -v sha256sum > /dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }

# One directory per group with its files, and one list of questions.
mkdir "$tmp/cases"
awk -v dir="$tmp/cases" '
    function open(name,  path) { path = dir "/" group "/" name; sub(/\/[^\/]*$/, "", path); if (!(path in made)) { system("mkdir -p \"" path "\""); made[path] = 1 } return dir "/" group "/" name }
    /^=== / { if (file) close(file); file = ""; group = $2; next }
    /^--- file / { if (file) close(file); file = open($3); printf "" > file; next }
    /^--- ask / { if (file) close(file); file = ""; print "ask " group " " $3; next }
    file { print > file; next }
    group { print }' "$cases" > "$tmp/questions"
packages=0 answers=0
while IFS= read -r line; do
    case $line in
        'ask '*)
            line=${line#ask }
            at="${line% *} ${line#* }"
            packages=$((packages+1))
            place=$tmp/cases/${line% *}/${line#* }
            for what in table review; do
                code=0
                "$program" "$what" "$tmp/cases/std" "$place" > "$tmp/$what" 2> "$tmp/$what.err" || code=$?
                echo "$code" > "$tmp/$what.code"
            done
            continue ;;
        'review sha256:'*)
            got=sha256:$({ printf 'makoto.review.v1\0'; cat "$tmp/review"; } | sha)
            [ "$(cat "$tmp/table.code") $(cat "$tmp/review.code")" = "0 0" ] || { cat "$tmp/review.err" >&2; fail "$at was refused"; }
            [ "$got" = "${line#review }" ] || { cat "$tmp/review" >&2; fail "$at has another review: $got"; } ;;
        'has '*)
            grep -qF -e "${line#has }" "$tmp/table" || { cat "$tmp/table" "$tmp/table.err" >&2; fail "$at does not have ${line#has }"; } ;;
        'table refused '*|'review refused '*)
            what=${line%% *} words=${line#* refused }
            [ "$(cat "$tmp/$what.code") $(cat "$tmp/review.code")" = "1 1" ] && [ ! -s "$tmp/$what" ] && [ ! -s "$tmp/review" ] || fail "$at was accepted by $what"
            [ "$what" = table ] || [ "$(cat "$tmp/table.code")" = 0 ] || fail "$at has no table"
            grep -qF -e "error[${words%% *}]: ${words#* }" "$tmp/$what.err" || { cat "$tmp/$what.err" >&2; fail "$at was not refused with $words"; } ;;
        *) fail "cannot read the line: $line" ;;
    esac
    answers=$((answers+1))
done < "$tmp/questions"
[ "$packages" -gt 0 ] || fail "no cases"
echo "table: $answers stored answers about $packages packages"
