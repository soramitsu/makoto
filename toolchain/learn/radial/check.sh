#!/bin/sh
# Rebuild the probe orders and compare them with the checked-in tables. Then
# rerun the sampler panels against their recorded results. The checks of the
# learner itself are in ../plane/check.sh.
# check.sh [SEED]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-radial-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
jobs=''
for mode in cover cover-tests first first-tests panel panel-tests thin thin-tests; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
for job in $jobs; do wait "$job"; done
"$tmp/cover-tests"
"$tmp/first-tests"
"$tmp/panel-tests"
"$tmp/thin-tests"

# Run the independent generators together and require each to succeed.
"$tmp/cover" > "$tmp/plan" & plan=$!
"$tmp/cover" --subunit > "$tmp/order" & order=$!
"$tmp/cover" --csv > "$tmp/cover.csv" & csv=$!
"$tmp/cover" --static > "$tmp/static.csv" & static=$!
"$tmp/first" 20000 97073 0 50 csv refresh > "$tmp/first.csv" & rows=$!
"$tmp/first" 20000 97073 0 50 table refresh > "$tmp/first.table" & table=$!
"$tmp/first" 1572864 97073 0 50 table refresh > "$tmp/clipped" & clipped=$!
"$tmp/panel" --models --trace > "$tmp/small.csv" 2> "$tmp/small.log" & small=$!
"$tmp/panel" --paths --models > "$tmp/paths.csv" 2> "$tmp/paths.log" & paths=$!
"$tmp/panel" --holdout --models --cap=68 --trace > "$tmp/holdout.csv" 2> "$tmp/holdout.log" & holdout=$!
"$tmp/panel" --fresh --models --cap=96 --trace > "$tmp/fresh.csv" 2> "$tmp/fresh.log" & fresh=$!
"$tmp/thin" --trace > "$tmp/thin.csv" 2> "$tmp/thin.log" & thin=$!
for job in "$plan" "$order" "$csv" "$static" "$rows" "$table" "$clipped" \
    "$small" "$paths" "$holdout" "$fresh" "$thin"; do wait "$job"; done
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

# Every row and probe of the small panel, as matched by an exhaustive
# reference that keeps all centers, degrees and quadratic forms.
[ "$(cksum < "$tmp/small.csv")" = '3961979505 94811' ]
[ "$(cksum < "$tmp/small.log")" = '3919039389 59137' ]

# The searches for thin bands, as matched by a separate implementation that
# lists every band again with other data structures. The band of case 1 is
# wider than the search assumes. Its labels agree on a simpler function,
# which is why only a contract or a full comparison can accept a result.
[ "$(cksum < "$tmp/thin.log")" = '261259503 38902' ]
cmp "$tmp/thin.csv" - <<'BANDS'
case,probes,first,cover,split,boundary,fit,stop,errors
0,512,0,512,0,0,0,budget,80
1,116,72,72,43,1,0,minimal-agreement,1491
2,396,372,372,22,2,0,minimal-agreement,0
3,68,23,23,23,3,19,minimal-agreement,0
4,348,328,328,17,2,1,minimal-agreement,0
5,50,32,32,18,0,0,minimal-agreement,0
6,115,77,77,25,2,11,minimal-agreement,0
7,526,500,500,24,2,0,minimal-agreement,0
BANDS

# The published table for examples/learn-radial. Give the function, first
# exact prefix, probes used, degree, number of cutoffs and center.
awk -F, '
    NR == 1 { next }
    !($1 in seen) { seen[$1] = 1; order[++n] = $1 }
    $9 == 0 && !($1 in first) { first[$1] = $5 }
    { used[$1] = $6; model[$1] = $10 " " $11 " " $12 " " $13 }
    END { for (i = 1; i <= n; i++) print order[i], first[order[i]], used[order[i]], model[order[i]] }
' "$tmp/paths.csv" > "$tmp/table"
cmp "$tmp/table" - <<'TABLE'
ring 40 41 2 2 113 131
quartic 31 35 4 1 142 117
frame 36 37 4 2 104 142
shells 43 45 2 3 136 122
TABLE

# Each byte function is learned exactly within its probe limit. Two in the
# original panel use all 68 probes. The rest stop at agreement.
awk -F, 'NR > 1 && $9 != 0 { exit 1 }
    $7 == "budget" { full++; if ($1 != "offset6") exit 1 }
    END { if (NR != 33 || full != 2) exit 1 }' "$tmp/holdout.csv"
awk -F, 'NR > 1 && ($7 != "minimal-agreement" || $9 != 0) { exit 1 }
    END { if (NR != 37) exit 1 }' "$tmp/fresh.csv"
grep -q '^offset2,2,256,active,68,63,' "$tmp/holdout.csv"
grep -q '^offset2,2,39,60686,14,237,0,2,[0-9]*,challenge,1,' "$tmp/holdout.log"
awk -F, '$1 == "thin" && $8 > 0 && !($2 in seen) { seen[$2] = 1; print $2, $3 }' \
    "$tmp/fresh.log" > "$tmp/first-change"
awk -F, '$1 == "thin" { print $2, $6 }' "$tmp/fresh.csv" >> "$tmp/first-change"
cmp "$tmp/first-change" - <<'THIN'
0 42
1 8
2 35
3 7
0 86
1 60
2 81
3 56
THIN

# A surprising check raises the number of cutoffs, and a confirmed one never
# does. No function measures the same point twice.
for log in small holdout fresh; do
    awk -F, '
        NR == 1 { next }
        ($1 "," $2 "," $4) in seen { exit 1 }
        { seen[$1 "," $2 "," $4] = 1 }
        $10 != "fit" && ($7 != $11) != ($8 > cuts) { exit 1 }
        { cuts = $8 }
    ' "$tmp/$log.log"
done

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
reject "$tmp/panel" --holdout --fresh
reject "$tmp/panel" --paths --cap=48
reject "$tmp/panel" --cap=1
reject "$tmp/panel" --cap=257
reject "$tmp/panel" --cap=
reject "$tmp/panel" --cap=8 --cap=9
reject "$tmp/panel" --unknown-long-option
reject "$tmp/panel" ''
reject "$tmp/thin" --tracing
reject "$tmp/thin" --trace extra
echo "radial probe orders and panels match"
