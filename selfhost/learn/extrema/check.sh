#!/bin/sh
# Test the extrema search and compare its programs with recorded results.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/selfhost/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extrema-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
jobs=''
for mode in tests panel transits policies windows; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
for job in $jobs; do wait "$job"; done

"$tmp/tests" & tests=$!
"$tmp/policies" > "$tmp/policies.csv" & policies=$!
"$tmp/windows" > "$tmp/windows.csv" & windows=$!
"$tmp/panel" > "$tmp/panel.out"
"$tmp/panel" --csv > "$tmp/panel.csv"
"$tmp/transits" > "$tmp/transits.out"
for job in "$tests" "$policies" "$windows"; do wait "$job"; done

# These two reports were first checked against an exact calculation with
# rational probabilities and direct scans.
cmp "$tmp/panel.out" - <<'END'
tides Max   uniform 234   refined 234 at tick 3377 (299 uniform + 213 local)   exact 234
  bounded 234 in 86 reads, certified gap 0
gates Max   uniform 197   refined 197 at tick 3101 (299 uniform + 213 local)   exact 197
  bounded 197 in 72 reads, certified gap 1
transit Min   uniform 84   refined 82 at tick 3947 (299 uniform + 213 local)   exact 82
bursts Max   uniform 170   refined 176 at tick 48 (299 uniform + 213 local)   exact 176
noise Max   uniform 153   refined 153 at tick 149 (299 uniform + 213 local)   exact 165
END
cmp "$tmp/transits.out" - <<'END'
Threshold <= 112, hit true in 124 reads, best 112 at tick 2952
Held-out hit probability 0.954, expected reads 163.8
Dip at tick 953 for 5 ticks, low 84, deficit 116 count-ticks
Dip at tick 1950 for 5 ticks, low 87, deficit 99 count-ticks
Dip at tick 2947 for 6 ticks, low 87, deficit 108 count-ticks
Dip at tick 3943 for 7 ticks, low 82, deficit 129 count-ticks
Darkest five ticks 953..=957, counts 84..=93 (4096 sequential reads)
END
awk -F, '
    NR == 1 { if ($0 != "tick,tides,gates,transit,bursts,noise") exit 1; low=256; next }
    $1 != NR-2 || NF != 6 { exit 1 }
    { for (i=2; i<=6; i++) if ($i > high[i]) high[i]=$i; if ($4 < low) low=$4 }
    END { if (NR != 4097 || high[2] high[3] low high[5] high[6] != "23419782176165") exit 1 }
' "$tmp/panel.csv"

# Mean calls, mean gap and exact rate from the published 65-trial table.
grep -E '^(tides|gates|bursts|noise),4096,Max,512,|^transit,4096,Min,512,' "$tmp/policies.csv" |
    cut -d, -f 1,5,7-9 > "$tmp/published"
cmp "$tmp/published" - <<'END'
transit,refined,512.00,3.015,63.08
transit,uniform,512.00,5.831,21.54
bursts,refined,512.00,0.862,81.54
bursts,uniform,512.00,10.908,21.54
gates,bounded,93.28,0.000,100.00
gates,refined,512.00,0.000,100.00
gates,uniform,512.00,0.815,43.08
noise,refined,512.00,4.369,16.92
noise,uniform,512.00,4.031,21.54
tides,bounded,68.62,0.000,100.00
tides,refined,512.00,0.154,92.31
tides,uniform,512.00,1.569,50.77
END
[ "$(wc -l < "$tmp/policies.csv")" -eq 97 ]
[ "$(wc -l < "$tmp/windows.csv")" -eq 11 ]

reject() {
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 2 ] && [ ! -s "$tmp/out" ] && grep -q '^usage: ' "$tmp/err"
}
reject "$tmp/panel" --CSV
reject "$tmp/panel" --csv extra
reject "$tmp/policies" 0
reject "$tmp/policies" 6x
reject "$tmp/policies" 10000
reject "$tmp/policies" 3 3
echo "extrema searches match"
