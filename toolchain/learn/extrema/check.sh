#!/bin/sh
# Test the extrema search and compare its programs with recorded results.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
data=$root/crates/makoto-learn/examples/extrema/data
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extrema-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
jobs=''
for mode in tests panel transits policies windows sensors open open_policies; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
cp "$here/panel.mkt" "$tmp/own.mkt"
sh "$here/build.sh" "$seed" "$tmp/own" "$tmp/own.mkt" & jobs="$jobs $!"
for job in $jobs; do wait "$job"; done

"$tmp/tests" & tests=$!
"$tmp/policies" > "$tmp/policies.csv" & policies=$!
"$tmp/windows" > "$tmp/windows.csv" & windows=$!
"$tmp/panel" > "$tmp/panel.out"
"$tmp/panel" --csv > "$tmp/panel.csv"
"$tmp/own" | cmp - "$tmp/panel.out"
"$tmp/transits" > "$tmp/transits.out"
for calls in 8 32 64 256 1024; do
    "$tmp/sensors" max "$calls" > "$tmp/max.$calls"
    "$tmp/sensors" min "$calls" > "$tmp/min.$calls"
done
"$tmp/open" "$data" > "$tmp/open.out" 2> "$tmp/credit"
"$tmp/open_policies" "$data" > "$tmp/open.csv" 2> "$tmp/credit2"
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

# Learned plans for packed sensor readings at five budgets. A separate
# program computed the same plans. Minima mirror maxima exactly.
for calls in 8 32 64 256 1024; do cmp "$tmp/max.$calls" "$tmp/min.$calls"; done
sed -n '/^policy,/,$p' "$tmp/max.256" > "$tmp/sensors.csv"
cmp "$tmp/sensors.csv" - <<'END'
policy,uniform_calls,searches,exact,top_1pct
uniform,256,101,6,94
region,0,101,5,99
lag,192,101,6,98
combined,0,101,2,100
tiebreak,192,101,6,98
weighted,128,101,6,97
half_lag,128,101,6,97
tuned,128,101,6,97
phased,64,101,101,101
learned_phases,16,101,2,101
weighted_phases,16,101,2,101
END
[ "$(cat "$tmp/max.8" "$tmp/max.32" "$tmp/max.64" "$tmp/max.256" "$tmp/max.1024" | cksum)" = "2903969897 4686" ]

# The reports on open recordings, checked the same way as the panel. The
# checksum covers all 252 rows without their times.
grep -q 'ODC-By 1.0' "$tmp/credit"
cmp "$tmp/credit" "$tmp/credit2"
cmp "$tmp/open.out" - <<'END'
Kepler flux (electrons/s, BKJD) Min  397874.8125 at 144.99888316356373 (row 613)
  Training threshold 398346.90625 over 985 rows, testing 3940 later rows
  Uniform  33/101 hits, 216.2 mean reads
  Stratified  30/101 hits, 185.0 mean reads
  Refined after 192  90/101 hits, 191.7 mean reads
Parkfield acceleration norm (cm/s², seconds) Max  5.3139460996513685 at 9.265 (row 1853)
  Training threshold 1.5329642076708772 over 1640 rows, testing 6560 later rows
  Uniform  101/101 hits, 7.9 mean reads
  Stratified  101/101 hits, 4.6 mean reads
  Refined after 192  101/101 hits, 7.9 mean reads
EEG C3 (µV, sample) Max  269 at 6041 (row 6041)
  Training threshold 103 over 1920 rows, testing 7680 later rows
  Uniform  101/101 hits, 33.8 mean reads
  Stratified  101/101 hits, 57.8 mean reads
  Refined after 192  101/101 hits, 33.8 mean reads
END
[ "$(sed '1d;s/,[0-9]*$//' "$tmp/open.csv" | cksum)" = "3568735641 24604" ]
# Refinement had the lowest mean gap of the three random methods in 51 of
# 54 cases and stratification in the rest.
awk -F, '
    NR > 1 { gap[$7]=$10 }
    $7 == "refined" {
        cases++
        if (gap["refined"] < gap["uniform"] && gap["refined"] < gap["stratified"]) refined++
        else if (gap["stratified"] < gap["uniform"]) stratified++
    }
    END { if (cases != 54 || refined != 51 || stratified != 3) exit 1 }
' "$tmp/open.csv"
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
reject "$tmp/sensors" mid
reject "$tmp/sensors" max 0
reject "$tmp/sensors" max 8193
reject "$tmp/sensors" max 8x
reject "$tmp/sensors" max 8 8
reject "$tmp/open"
reject "$tmp/open_policies" "$data" extra
mkdir "$tmp/bad" "$tmp/bad/astronomy" "$tmp/bad/seismology" "$tmp/bad/neuroscience"
cp "$data/seismology/parkfield.csv" "$tmp/bad/seismology/"
cp "$data/neuroscience/eeg.csv" "$tmp/bad/neuroscience/"
# Repeat the first row in place of the second, so time stands still.
awk 'NR == 3 { print first; next } { first=$0; print }' "$data/astronomy/kepler.csv" \
    > "$tmp/bad/astronomy/kepler.csv"
status=0
"$tmp/open" "$tmp/bad" > "$tmp/out" 2> "$tmp/err" || status=$?
[ "$status" -eq 1 ]
[ ! -s "$tmp/out" ]
grep -q malformed "$tmp/err"
echo "extrema searches match"
