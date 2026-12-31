#!/bin/sh
# Compare the common modes in both invocations, then replay the historical
# miss against its two rows from the full 512-teacher sweep.
set -eu
export LC_ALL=C
if [ "$#" -gt 2 ] || { [ "$#" -eq 2 ] && [ "$2" != --archive ]; }; then
    echo "usage: $0 [SEED [--archive]]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-multiple.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" counterexamples "$tmp/study" "$tmp/tests"
"$tmp/tests"
refuse() {
    rc=0
    "$tmp/study" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 2 && test ! -s "$tmp/out" && grep -q '^usage: counterexamples ' "$tmp/err" || exit 1
}
refuse ''
refuse --bit --bit
refuse --multiple --bit extra
refuse --fresh --bit
refuse --parity-case ''
refuse --multiple-with-truncated-suffix
refuse --paired --bit
refuse --held ''
refuse --twenty-two-validation-extra
refuse --seventeen-validation-superfluous-argument
refuse --twenty-two-validation --bit
refuse --cancellations --paired

# The wide study runs with no flags. Enabling parity adds a row per
# teacher and two columns, without changing the original 960 fits.
"$tmp/study" > "$tmp/wide.csv"
"$tmp/study" --bit > "$tmp/wide-bit.csv"
awk -F, 'NR==1 || $4!="bit"' "$tmp/wide-bit.csv" | cut -d, -f1-27 > "$tmp/common"
cmp "$tmp/wide.csv" "$tmp/common"
{
    echo 'mode panels checks discovered exact exhausted mismatches queries refits points ranges shifts feedback_queries feedback_found bits orderings'
    awk -F, '
        NR > 1 {
            k=$4; n[k]++; checks[k]+=$6; found[k]+=($9>0); exact[k]+=($5=="exact")
            failed[k]+=($5=="exhausted"); misses[k]+=$7; calls[k]+=$8
            refits[k]+=$10; points[k]+=$12; ranges[k]+=$20; shifts[k]+=$21
            requests[k]+=$26; hits[k]+=$27; bits[k]+=$28; orders[k]+=$29
        }
        END {
            for (k in n) print k,n[k],checks[k],found[k],exact[k],failed[k],misses[k],
                calls[k],refits[k],points[k],ranges[k],shifts[k],requests[k],hits[k],bits[k],orders[k]
        }' "$tmp/wide-bit.csv" | sort
    (cd "$tmp" && cksum wide.csv wide-bit.csv)
} > "$tmp/wide-report"
diff -u "$here/wide.txt" "$tmp/wide-report"

"$tmp/study" --multiple > "$tmp/multiple.csv"
"$tmp/study" --multiple --bit > "$tmp/multiple-bit.csv"
"$tmp/study" --fresh > "$tmp/fresh.csv"
"$tmp/study" --parity-case > "$tmp/parity-case.csv"
awk -F, 'NR==1 || $4 ~ /^(off|boundary|auto|guided|opaque|opaque2x|feedback)$/' \
    "$tmp/multiple-bit.csv" | cut -d, -f1-27 > "$tmp/common"
cmp "$tmp/multiple.csv" "$tmp/common"
awk -F, '$1=="multi_wide" && $2==32 && $3==2049' "$tmp/fresh.csv" > "$tmp/selected"
awk -F, '$4=="feedback" || $4=="bit"' "$tmp/parity-case.csv" > "$tmp/replayed"
cmp "$tmp/selected" "$tmp/replayed"
# Retain call and refusal counts separately from the byte-level fixture.
{
    echo 'suite mode panels checks exact exhausted queries found refits corrections feedback_queries feedback_found bits orderings'
    for suite in multiple-bit fresh parity-case; do
        awk -F, -v suite="$suite" '
            NR > 1 {
                k=$4; n[k]++; checks[k]+=$6; exact[k]+=($5=="exact")
                failed[k]+=($5=="exhausted"); calls[k]+=$8; found[k]+=$9
                refits[k]+=$10; corrections[k]+=$12; requests[k]+=$26
                hits[k]+=$27; bits[k]+=$28; orders[k]+=$29
            }
            END {
                for (k in n) print suite,k,n[k],checks[k],exact[k],failed[k],calls[k],
                    found[k],refits[k],corrections[k],requests[k],hits[k],bits[k],orders[k]
            }' "$tmp/$suite.csv" | sort
    done
    (cd "$tmp" && cksum multiple.csv multiple-bit.csv fresh.csv parity-case.csv)
} > "$tmp/report"
diff -u "$here/multiple.txt" "$tmp/report"

# Replay every historical option on request. The default CI selection
# covers both field orders, two and four guards, all four unbinned
# families, a cross-suite filter and two held-out parity misses.
summary() {
    file="$tmp/archive/$suite.csv"
    set -- $(cksum < "$file")
    awk -F, -v suite="$suite" -v checksum="$1" -v bytes="$2" '
        NR > 1 && NF != 29 { exit 1 }
        $4 == "feedback" {
            panels++; checks+=$6; ordered+=($5=="exact"); calls+=$8; orders+=$29
        }
        $4 == "bit" {
            parity+=($5=="exact"); requests+=$8; bits+=$28
        }
        END {
            print suite,NR-1,panels,checks,ordered,calls,orders,parity+0,requests,bits,checksum,bytes
        }' "$file"
}
mkdir "$tmp/archive"
case ${2:-} in
    --archive)
        tail -n +2 "$here/archive.txt" > "$tmp/expected"
        test "$(wc -l < "$tmp/expected")" -eq 80
        workers=4
        ;;
    '')
        awk '$1 ~ /^(paired|held|cancellations|eighteen-eleven|twenty-two-holdout)$/' \
            "$here/archive.txt" > "$tmp/expected"
        test "$(wc -l < "$tmp/expected")" -eq 5
        workers=1
        ;;
esac
# Each process has separate streams. Compare in fixture order even if
# the independent searches finish out of order.
cut -d ' ' -f 1 "$tmp/expected" > "$tmp/names"
xargs -P "$workers" -n 1 sh -ec '
    case $2 in ""|*[!a-z-]*) exit 1 ;; esac
    "$1/study" "--$2" > "$1/archive/$2.csv"
' sh "$tmp" < "$tmp/names"
while read -r suite; do summary; done < "$tmp/names" > "$tmp/actual"
diff -u "$tmp/expected" "$tmp/actual"
# A focused run must reproduce both policy rows from the unfiltered
# parent stream. The quick check includes both parents of cancellations.
awk -F, '$4=="feedback" || $4=="bit"' "$tmp/archive/cancellations.csv" > "$tmp/replayed"
awk -F, 'NR==FNR { selected[$1,$2,$3]=1; next }
    ($1,$2,$3) in selected' "$tmp/replayed" "$tmp/archive/paired.csv" "$tmp/archive/held.csv" > "$tmp/selected"
test "$(wc -l < "$tmp/selected")" -eq 28
cmp "$tmp/selected" "$tmp/replayed"
if [ "${2:-}" = --archive ]; then
    awk -F, '
        FNR==1 { focused=0; next }
        $4=="off" && ($3 < 8001 || $3 > 8032) { focused=1 }
        $4=="feedback" || $4=="bit" {
            if (focused) { replays[$0]++; n++ }
            else { original[$0]++; m++ }
        }
        END {
            if (n != 246 || m != 139776) exit 1
            for (row in replays) if (replays[row]!=1 || original[row]!=1) exit 1
        }' "$tmp"/archive/*.csv
    # Compare the combined row in docs/learn-adaptive.md against the
    # original panels only. The --two controls use all eleven modes.
    awk -F, '
        FNR==1 { focused=0; next }
        archive && $4=="off" && ($3 < 8001 || $3 > 8032) { focused=1 }
        !focused && ($4=="feedback" || $4=="bit") {
            k=$4; panels[k]++; checks[k]+=$6; misses[k]+=$7
            exact[k]+=($5=="exact"); calls[k]+=$8; orders[k]+=$29
        }
        END {
            for (k in panels)
                if (panels[k]!=70528 || checks[k]!=364033184) exit 1
            if (exact["bit"]!=70521 || misses["bit"]!=16 || calls["bit"]!=103326208) exit 1
            if (exact["feedback"]!=70528 || misses["feedback"]!=0 ||
                calls["feedback"]!=80362333 || orders["feedback"]!=238488006) exit 1
        }' "$tmp/wide-bit.csv" "$tmp/multiple-bit.csv" "$tmp/fresh.csv" archive=1 "$tmp"/archive/*.csv
fi
cat "$tmp/report"
