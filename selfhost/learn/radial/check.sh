#!/bin/sh
# Rebuild the probe orders and compare them with the checked-in tables.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/selfhost/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-radial-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for mode in cover cover-tests first first-tests; do sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode"; done
"$tmp/cover-tests"
"$tmp/first-tests"

# Run the independent generators together and require each to succeed.
"$tmp/cover" > "$tmp/plan" & plan=$!
"$tmp/cover" --subunit > "$tmp/order" & order=$!
"$tmp/cover" --csv > "$tmp/cover.csv" & csv=$!
"$tmp/cover" --static > "$tmp/static.csv" & static=$!
"$tmp/first" 20000 97073 0 50 csv refresh > "$tmp/first.csv" & rows=$!
"$tmp/first" 20000 97073 0 50 table refresh > "$tmp/first.table" & table=$!
"$tmp/first" 1572864 97073 0 50 table refresh > "$tmp/clipped" & clipped=$!
for job in "$plan" "$order" "$csv" "$static" "$rows" "$table" "$clipped"; do wait "$job"; done
cmp "$tmp/plan" "$here/plan.mkt"
cmp "$tmp/order" "$here/order.mkt"
cmp "$tmp/clipped" "$here/clipped.mkt"

# The CSV describes the same path. Every row must account for its rings.
awk -F, 'NR > 10 { print "    " $2 ", " $3 ", " $4 "," }' "$tmp/cover.csv" > "$tmp/path"
sed -n '4,250p' "$here/plan.mkt" | cmp - "$tmp/path"
awk -F, '
    FNR == 1 { next }
    ($2 "," $3) in seen || $1 != FNR-1 { exit 1 }
    { seen[$2 "," $3] = 1 }
    FNR > 10 && ($4-$5 != $6 || (FNR > 11 && $4 != left)) { exit 1 }
    FNR > 10 { left = $6 }
    END { if (NR != 257) exit 1 }
' "$tmp/cover.csv"
# Before any miss is recorded both rankings agree. They separate later.
sed -n 11p "$tmp/cover.csv" > "$tmp/head"
sed -n 11p "$tmp/static.csv" | cmp - "$tmp/head"
if cmp -s "$tmp/cover.csv" "$tmp/static.csv"; then exit 1; fi
awk -F, 'NR > 1 { print $2+256*$3 }' "$tmp/first.csv" > "$tmp/points"
sed -n '3,$p' "$tmp/first.table" | tr -cs '0-9' '\n' | sed '/^$/d' | cmp - "$tmp/points"

reject() {
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 2 ] && [ ! -s "$tmp/out" ] && grep -q '^usage: ' "$tmp/err"
}
reject "$tmp/cover" --csv --subunit
reject "$tmp/cover" --static --csv
reject "$tmp/cover" --subunit --csv extra
reject "$tmp/first" 0 1 0 50 csv
reject "$tmp/first" 2000001 1 0 50 csv
reject "$tmp/first" 10 1 3 50 csv
reject "$tmp/first" 10 1 0 101 csv
reject "$tmp/first" 10 1 1 50 csv refresh
reject "$tmp/first" 10 1 0 50 rust
reject "$tmp/first" 10 1 0 50 csv refresh extra
echo "radial probe orders match"
