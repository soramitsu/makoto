#!/bin/sh
# Keep live launcher controls small. The full archive runs are separate.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
runner=$here/../minimize_big.sh
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

stage=$tmp/development
sh "$root/toolchain/maintainer/signed-bytes/build.sh" "$seed" "$stage" check
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/layout" layout "$stage"
sh "$here/layout/check.sh" "$tmp/layout"
sh "$here/layout/links-check.sh" "$tmp/layout" "$seed" "$stage/checked"
for mode in tests box-tests fixed-tests replay-tests plan-tests search-tests checked-tests trace-tests; do
    sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/$mode" "$mode" "$stage"
    "$tmp/$mode"
done
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/inspect" inspect
sh "$here/inspect-check.sh" "$tmp/inspect"
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/search" search "$stage"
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
# Inspection reads a saved trace without loading the package or measuring
# a point. Keep the exact report for an empty run, including the guide.
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/learn" trace
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/checkpoints" checkpoint-cases
sh "$here/checkpoint-cases.sh" "$tmp/checkpoints" "$tmp/inspect" "$tmp/learn"
cat > "$tmp/saved" <<'JSON'
{"item":"cost::loss","guide":"cost::near","schema":"makoto.learn.observations.v1",
 "domain":{"kind":"box","min":["-3"],"max":[null]},"teacher_model":"m",
 "observations":[],"input_types":["BigInt"],"output_type":"BigInt","outside_domain":[]}
JSON
"$tmp/learn" --inspect "$tmp/saved" > "$tmp/table"
cmp "$tmp/table" - <<'TABLE'
cost::loss(BigInt) -> BigInt
No measurements in the domain.
TABLE
"$tmp/learn" --json --inspect "$tmp/saved" > "$tmp/message"
cmp "$tmp/message" - <<'JSON'
{"kind":"learn","report":{"best":null,"domain":{"kind":"box","max":[null],"min":["-3"]},"evaluations":0,"guide":"cost::near","input_types":["BigInt"],"item":"cost::loss","observations":[],"output_type":"BigInt","outside_domain":[],"schema":"makoto.learn.observations.v1","teacher_model":"m"},"schema":"makoto.kamotsu.message.v0"}
JSON
bad_save() {
    expected=$1
    shift
    status=0
    "$tmp/learn" "$@" > "$tmp/stdout" 2> "$tmp/stderr" || status=$?
    test "$status" -eq "$expected"
    test ! -s "$tmp/stdout"
    test -s "$tmp/stderr"
}
bad_save 2 --inspect
bad_save 2 --inspect "$tmp/saved" extra
bad_save 2 --json --resume "$tmp/saved"
bad_save 1 --inspect "$tmp/missing"
for edit in 's/observations.v1/observations.v2/' 's/"guide"/"other"/' \
    's/"guide"/"item"/' 's/"BigInt"\]/123]/' 's/"guide":"cost::near"/"guide":7/' \
    's/"domain"/"missing"/' 's/"outside_domain"/"missing"/' '$d'; do
    sed "$edit" "$tmp/saved" > "$tmp/bad"
    if cmp -s "$tmp/saved" "$tmp/bad"; then exit 1; fi
    bad_save 1 --json --inspect "$tmp/bad"
    grep -F "$tmp/bad" "$tmp/stderr" > /dev/null
done
echo 'Saved-search inspection matched the table and JSON report and refused 12 invalid calls or files.'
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
