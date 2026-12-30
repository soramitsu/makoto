#!/bin/sh
# Exercise the archived summary without running a training job.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fitted-summary.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/build.sh" "$tmp"
driver=$tmp/fitted_summary

# SHA-256 of the former summary's full Markdown output, including model
# order, both success tables, paired counts and all blank lines.
gzip -cd < "$here/../fitted.csv.gz" > "$tmp/archive"
"$driver" "$tmp/archive" > "$tmp/report"
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/report")
else
    digest=$(shasum -a 256 < "$tmp/report")
fi
if [ "${digest%% *}" != bd5a84773d7a90e70cca5c74b09afe01be67bb9802be3a9793f3e0ac5e4d475b ]; then
    echo "fitted-guide report mismatch" >&2
    exit 1
fi
# Exercise the public launcher without a package compiler.
KAMOTSU="$tmp/unavailable" sh "$here/../../fitted.sh" --summary > "$tmp/launched"
cmp "$tmp/report" "$tmp/launched"

# Case matching must be independent of row and column order.
awk -F, '{
    sub(/\r$/, "", $NF)
    row=""
    for (j=NF; j>0; j--) row=row "\"" $j "\"" (j>1 ? "," : "")
    if (NR==1) print row
    else lines[NR]=row
} END {for (i=NR; i>1; i--) print lines[i]}' "$tmp/archive" > "$tmp/reversed"
"$driver" "$tmp/reversed" > "$tmp/other"
cmp "$tmp/report" "$tmp/other"
echo "matched the archived report in both input orders"

# 16+240 is a hit at the budget, 16+241 a miss. For an unsuccessful fit,
# retain the exact search and credit an earlier training hit if present.
cat > "$tmp/one" <<'TRIALS'
family,dimensions,case,level,search,model,training,training_hit,calls,hit
distance,1,17,99%,default,,0,,250,250
distance,1,17,99%,exact,,0,,193,193
distance,1,17,exact,default,,0,,256,
distance,1,17,exact,exact,,0,,192,192
distance,1,17,99%,fitted-16,tree,16,,240,240
distance,1,17,exact,fitted-16,tree,16,,241,241
distance,1,17,99%,fitted-64,none,64,7,,
distance,1,17,exact,fitted-64,none,64,,,
TRIALS
"$driver" "$tmp/one" > "$tmp/report"
grep -Fqx '| distance | 1 | 100%, 250 | 100%, 193 | 100%, 240 | 100%, 256 | 100%, 193 | 100%, 7 | 1, 0 |' "$tmp/report"
grep -Fqx '| distance | 1 | 0%, > | 100%, 192 | 100%, 241 | 0%, > | 100%, 192 | 100%, 256 | 1, 0 |' "$tmp/report"
grep -Fqx '| distance | 99% | 0 / 0 / 1 | 0 / 0 / 1 | 0 / 1 / 0 | 1 / 0 / 0 |' "$tmp/report"
grep -Fqx 'Fitted models: fitted-16 tree 1, fitted-64 none 1' "$tmp/report"
sed 's/,tree,/,"tree ""mixed""",/' "$tmp/one" > "$tmp/quoted"
"$driver" "$tmp/quoted" > "$tmp/report"
grep -Fqx 'Fitted models: fitted-16 tree "mixed" 1, fitted-64 none 1' "$tmp/report"
echo "checked budget boundaries, failed fits and training hits"

# Reject corrupt rows before emitting any part of the Markdown report.
reject() {
    status=0
    "$driver" "$tmp/bad" > "$tmp/report" 2> "$tmp/error" || status=$?
    if [ "$status" -ne 1 ] || [ -s "$tmp/report" ] || \
        ! grep -Fqx 'invalid, duplicate or incomplete fitted-guide trial' "$tmp/error"; then
        echo "expected refusal for $1, got status $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}
head -8 "$tmp/one" > "$tmp/bad"
reject missing
cat "$tmp/one" > "$tmp/bad"
tail -1 "$tmp/one" >> "$tmp/bad"
reject duplicate
while read -r label row column replacement; do
    awk -F, -v OFS=, -v n="$row" -v k="$column" -v text="$replacement" \
        'NR==n {$k=text} {print}' "$tmp/one" > "$tmp/bad"
    reject "$label"
done <<'MUTATIONS'
header 1 4 family
instance 2 3 18
threshold 2 4 unknown
search 5 5 unknown
training 6 7 64
late-training 6 8 17
changed-fit 7 6 constant
missing-guide 8 9 64
training-order 9 8 5
hit-disagreement 3 10 192
budget 4 9 257
MUTATIONS
echo "rejected 13 invalid CSVs"
