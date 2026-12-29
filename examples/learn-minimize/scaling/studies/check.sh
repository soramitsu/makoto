#!/bin/bash
# Expected lines are selected outputs of the original independent readers.
# Include first-hit counts, charged calls, medians, intervals and load order.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
cd "$here"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${STUDY_DRIVER:-}" ]; then
    sh studies/build.sh "$tmp/report"
    STUDY_DRIVER=$tmp/report/target/debug/study_report
fi
if [ -z "${COMPARE_DRIVER:-}" ]; then
    sh compare/build.sh "$tmp/compare"
    COMPARE_DRIVER=$tmp/compare/target/debug/trial_compare
fi
if [ -z "${TARGET_DRIVER:-}" ]; then
    mkdir "$tmp/time"
    sh timing/build.sh "$tmp/time"
    TARGET_DRIVER=$tmp/time/target/debug/target_time
fi
export STUDY_DRIVER COMPARE_DRIVER TARGET_DRIVER
while read -r study id _; do
    case $study in \#*|'') continue ;; esac
    echo "Checking $study"
    if [ "$id" = 1 ]; then
        ./study.sh "$study" --pilot wide/unconditional.csv.gz > "$tmp/report.txt"
    else
        ./study.sh "$study" > "$tmp/report.txt"
    fi
    sed -n "s/^$study //p" studies/expected.txt > "$tmp/expected"
    [ -s "$tmp/expected" ]
    while IFS= read -r line; do
        grep -Fqx "$line" "$tmp/report.txt" || {
            echo "missing result for $study" >&2
            echo "$line" >&2
            exit 1
        }
    done < "$tmp/expected"
    if [ "$id" = 1 ]; then
        grep -Fxq "Pilot cases worse / later / worse prefixes 23 6 6708" "$tmp/report.txt"
    fi
    ./study.sh "$study" --changes > "$tmp/changes"
    [ "$(wc -l < "$tmp/changes")" -gt 1 ]
done < studies/cohorts.txt

reject() {
    if "$@" > "$tmp/accepted" 2> "$tmp/error"; then
        echo "unexpectedly accepted changed input for $*" >&2
        exit 1
    fi
}
# Verify the clock-independent comparison with a genuine altered timing
# and separately exercise schema and calibration failures.
gzip -cd < ridge6/isolated.csv.gz > "$tmp/isolated"
sed '2s/,[0-9]*$/,1/' "$tmp/isolated" > "$tmp/new"
"$STUDY_DRIVER" 2 "$tmp/new" 1 > "$tmp/measured"
sed '2s/,[0-9]*$/,0/' "$tmp/isolated" > "$tmp/zero"
reject "$STUDY_DRIVER" 2 "$tmp/zero" 1
sed '2s/^[^,]*/current current prior/' "$tmp/isolated" > "$tmp/order"
reject "$STUDY_DRIVER" 2 "$tmp/order" 1
sed '$d' "$tmp/isolated" > "$tmp/truncated"
reject "$STUDY_DRIVER" 2 "$tmp/truncated" 1
gzip -cd < wide/short.csv.gz | sed '2s/,[0-9]*$/,999/' > "$tmp/bad"
reject "$STUDY_DRIVER" 6 "$tmp/bad" short 0
mkdir "$tmp/pilot"
for path in "$here"/wide/*.csv*; do ln -s "$path" "$tmp/pilot/"; done
gzip -cd < wide/weier-a.csv.gz | sed '2s/64002125/64002124/' > "$tmp/pilot/weier-a.csv"
reject ./study.sh wide "$tmp/pilot"
grep -q "altered non-time fields" "$tmp/error"
echo "19 historical studies, $(wc -l < studies/expected.txt | tr -d ' ') report lines and five negative controls passed"
