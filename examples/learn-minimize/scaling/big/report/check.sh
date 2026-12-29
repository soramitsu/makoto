#!/bin/sh
# Compare complete Markdown reports, including row order and whitespace,
# with the original published-trial reporter. No solver or Python needed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/big-report-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/build.sh" "$tmp"
driver=$tmp/target/debug/big_report
while read -r name expected; do
    gzip -cd < "$here/../$name.csv.gz" > "$tmp/$name.csv"
    "$driver" "$tmp/$name.csv" "$name.csv.gz" > "$tmp/report"
    digest=$(shasum -a 256 "$tmp/report")
    if [ "${digest%% *}" != "$expected" ]; then
        echo "$name: report mismatch" >&2
        exit 1
    fi
done <<'ARCHIVES'
trials 2ee524d70ff7ecd38ae5a53e67cb785ac785cd3deee799c0d3278f623bb1130e
guides b5542ef6e9265ac4af8630952e6c3fc4c89e12471c3d35de69a2130d20c0bbc3
pools c75ce635e66d63c60c548dd807d504608938b18bc136af7f04aa47a0413fd21d
ARCHIVES
echo "matched all three archived reports byte for byte"

# Two cases, one miss. Only the median of the first threshold is finite.
head -7 "$tmp/trials.csv" > "$tmp/two"
"$driver" "$tmp/two" two.csv > "$tmp/expected"
grep -Fqx '| quadratic | Random | 50%, 101, > | 0% | 0% | 2^-8 | 0.44 |' "$tmp/expected"
# Reverse the columns, quote every field and use CRLF records.
awk -F, '{for (i=NF; i>0; i--) printf "\"%s\"%s", $i, (i==1 ? "\r\n" : ",")}' \
    "$tmp/two" > "$tmp/reversed"
"$driver" "$tmp/reversed" two.csv > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"

head -6 "$tmp/two" > "$tmp/missing"
cat "$tmp/two" > "$tmp/duplicate"
tail -1 "$tmp/two" >> "$tmp/duplicate"
awk -F, -v OFS=, 'NR==2 {$4=9} {print}' "$tmp/two" > "$tmp/unpaired"
awk -F, -v OFS=, 'NR==2 {$7=257} {print}' "$tmp/two" > "$tmp/late"
awk -F, -v OFS=, 'NR==3 {$8=3} {print}' "$tmp/two" > "$tmp/reordered"
awk -F, -v OFS=, 'NR==2 {$10="NaN"} {print}' "$tmp/two" > "$tmp/gap"
awk -F, -v OFS=, 'NR==2 {$5="unknown"} {print}' "$tmp/two" > "$tmp/method"
for bad in missing duplicate unpaired late reordered gap method; do
    if "$driver" "$tmp/$bad" bad.csv > "$tmp/report" 2>/dev/null || [ -s "$tmp/report" ]; then
        echo "accepted or partially reported $bad CSV" >&2
        exit 1
    fi
done
echo "checked censored ranks, reordered columns and seven invalid inputs"
