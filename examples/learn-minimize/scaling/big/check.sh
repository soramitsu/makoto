#!/bin/sh
# Keep live launcher controls small. The full archive runs are separate.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/selfhost/makoto-seed}
runner=$here/../minimize_big.sh
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

stage=$tmp/development
sh "$root/selfhost/maintainer/signed-bytes/build.sh" "$seed" "$stage" check
sh "$root/selfhost/learn/big/build.sh" "$seed" "$tmp/layout" layout "$stage"
sh "$here/layout/check.sh" "$tmp/layout"
sh "$here/layout/links-check.sh" "$tmp/layout" "$seed" "$stage/checked"
for mode in tests replay-tests plan-tests search-tests; do
    sh "$root/selfhost/learn/big/build.sh" "$seed" "$tmp/$mode" "$mode" "$stage"
    "$tmp/$mode"
done
sh "$root/selfhost/learn/big/build.sh" "$seed" "$tmp/inspect" inspect
sh "$here/inspect-check.sh" "$tmp/inspect"
sh "$root/selfhost/learn/big/build.sh" "$seed" "$tmp/search" search "$stage"
sh "$here/checkpoint-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/typed-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/machine-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/model-check.sh" "$tmp/search"
sh "$here/aggregate-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/sequence-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/window-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/history-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/graph-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/guide-check.sh" "$tmp/search" "$tmp/inspect"
sh "$here/archive.sh"

# Keep these samples in the same order as the published study. Include
# the header and exclude only the machine-dependent search time.
compare() {
    cut -d, -f1-12 "$tmp/live" > "$tmp/actual"
    cut -d, -f1-12 "$tmp/selected" > "$tmp/expected"
    cmp "$tmp/expected" "$tmp/actual"
}

# Restore requested case/method order, including searches that finish early.
"$runner" --csv --bits 8 --dims 1 --families quadratic --jobs 2 \
    --methods random,lines,model --cases 3 > "$tmp/live"
gzip -dc "$here/trials.csv.gz" > "$tmp/trials"
awk -F, 'NR == 1 || ($1 == "quadratic" && $2 == 8 && $3 == 1 && $4 < 3)' \
    "$tmp/trials" > "$tmp/selected"
compare

# A tilted cost exercises the multi-axis fit. Needle has long flat lines
# where the three guides must leave the true call budget intact.
"$runner" --csv --families quadratic,needle,rounded --bits 64 --dims 1,2 \
    --methods model,guided,unrelated,opposite --case 0 --jobs 2 > "$tmp/live"
gzip -dc "$here/guides.csv.gz" > "$tmp/guides"
awk -F, 'NR == 1 || ($1 ~ /^(quadratic|needle|rounded)$/ && $2 == 64 && $3 <= 2 && $4 == 0)' \
    "$tmp/guides" > "$tmp/selected"
compare

"$runner" --csv --families quadratic --bits 1024 --dims 3 --case 0 \
    --pool 2000 --budget 64 --jobs 2 > "$tmp/live"
gzip -dc "$here/pools.csv.gz" > "$tmp/pools"
awk -F, 'NR == 1 || ($1 == "quadratic" && $2 == 1024 && $3 == 3 && $4 == 0)' \
    "$tmp/pools" > "$tmp/selected"
compare

# A traced pool run exercises all guide names and numeric group ordering.
"$runner" --trace --families quadratic --bits 64,8 --dims 1 --case 0 \
    --jobs 2 --pool 40 --budget 5 --by bits --methods random,lines,model,guided,opposite,unrelated > "$tmp/table"
[ "$(grep -c '^quadratic .* bits, 1 coordinates, case 0,' "$tmp/table")" -eq 12 ]
[ "$(grep -c '^| 8 |' "$tmp/table")" -eq 6 ]
[ "$(grep -c '^| 64 |' "$tmp/table")" -eq 6 ]
grep '^| [0-9]' "$tmp/table" > "$tmp/summary"
sed -n '1p' "$tmp/summary" | grep -q '^| 8 | random |'
sed -n '12p' "$tmp/summary" | grep -q '^| 64 | opposite |'
if grep -q '^quadratic,' "$tmp/table"; then exit 1; fi

if "$runner" --families quadratic --methods random,unknown --csv > "$tmp/rejected" 2> "$tmp/error"; then
    echo 'Accepted an unknown method' >&2
    exit 1
fi
[ ! -s "$tmp/rejected" ]
[ -s "$tmp/error" ]
echo 'Arbitrary-precision CSV, trace, summary and refusal checks passed.'
