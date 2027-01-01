#!/bin/sh
# Run the installed driver, including its own proof and interpreter stages.
set -eu
[ "$#" = 2 ] || { echo 'usage: standalone-check.sh SEED KAMOTSU' >&2; exit 2; }
case "$1" in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
case "$2" in /*) driver=$2 ;; *) driver=$PWD/$2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-command.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
export KAMOTSU_EVIDENCE_CACHE=off
export XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/work" ELAN_HOME="$tmp/no-elan" OPTIMIZE=${OPTIMIZE:--O0}
mkdir "$tmp/work" "$tmp/root"
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/standalone_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json \
    toolchain/learn/exact/lex_noise_test toolchain/learn/exact/lex_inputs_test
cd "$tmp/root"
check() { "$tmp/check" "$@"; }
learn() { "$driver" --package "$PWD" learn "$@"; }
record() {
    package=$1
    shift
    "$driver" --package "$package" --message-format json learn "$@" >message
}
refuse() {
    reason=$1
    shift
    code=0
    "$driver" --package "$PWD" --message-format json learn "$@" </dev/null >out 2>err || code=$?
    if [ "$code" != 1 ] || grep -Fq '"kind":"learn"' out || ! grep -Fq "$reason" out; then
        echo "expected refusal containing '$reason' (exit $code)" >&2
        cat out err >&2
        exit 1
    fi
    grep -Fq '"code":"K0603"' out
    test ! -e rejected
    test -z "$(find "$TMPDIR" -name 'exact-table-*' -print)"
    test -z "$(find . -name 'run-*' -print)"
}

sed -n '1p' "$here/recorded-array.txt" >rows.json
learn --examples rows.json --out rows >out
cat rows/learn.json out >actual
sed '1d' "$here/recorded-array.txt" >expected
diff -u expected actual
cp -R rows "$tmp/saved"
refuse 'output must be a new directory' --examples missing.json --out rows
diff -r "$tmp/saved" rows
wrong=sha256:1111111111111111111111111111111111111111111111111111111111111111
refuse 'reviewed specification' --examples rows.json --expect-review "$wrong" --out rejected
grep -Fq 'differs from' out
cases=0
while IFS='|' read -r reason row; do
    cases=$((cases+1))
    printf '%s' "$row" >bad.json
    refuse "$reason" --examples bad.json --out rejected
done <"$here/malformed-tables.txt"
test "$cases" = 11

cp "$here/../../../examples/learn-bigint/observations.json" .
record "$PWD" --examples observations.json --out observed
check exact observed
check noisy >noisy.json
refuse 'reproduces every observation exactly' --examples noisy.json --out rejected
limit=$(sed -n 's/.*rerun with --max-error \([0-9][0-9]*\).*/\1/p' out)
test -n "$limit"
record "$PWD" --examples noisy.json --max-error "$limit" --out noisy
check budget noisy "$limit"

# This fixture may either close all obligations or refuse with their IDs.
check large >large.json
code=0
record "$PWD" --examples large.json --out large 2>err || code=$?
if [ "$code" = 0 ]; then
    check exact large
else
    test "$code" = 1
    test ! -e large
    for text in 'contract examples do not prove' 'Open obligations: model::@example' 'of 11 candidates' 'Nothing was written'; do
        grep -Fq "$text" message err
    done
fi

# Clamp below zero and above u64::MAX, even for a 9,001-bit input.
check scale >scale.json
record "$PWD" --examples scale.json --as scale::up --out scaled
check scale-fit scaled
"$driver" --package scaled prove
check limits >limits.json
record scaled --evaluate --item scale::up --inputs "$PWD/limits.json"
check clamp
grep -Fq '18446744073709551615' scaled/src/scale.spec.mkt

# Bare numbers and quoted numbers must keep the same low bits. Fit, prove,
# test natively and evaluate the published package on the same large integer.
check mixed >mixed.json
record "$PWD" --examples mixed.json --out mixed
check mixed-fit mixed
test ! -e Kamotsu.toml
"$driver" --package mixed prove
"$driver" --package mixed test --native
"$driver" --package mixed build --release --unreviewed
x=$(check x)
for row in "[$x]" "\"$x\""; do
    record mixed --evaluate --item model::predict --input "$row"
    check predict
done
# An unnamed model can live outside a package's module list. Naming the
# same absent module explicitly must fail. Neither operation edits cost.
mkdir source source/src
(
    cd source
    cat >Kamotsu.toml <<'MANIFEST'
[package]
name = "costs"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["cost"]
MANIFEST
    echo 'pub fn one(x: u8) -> u8 { x }' >src/cost.mkt
    cat >src/cost.spec.mkt <<'SPEC'
pub fn one(x: u8) -> u8 ensures result == x;
example one(1) admits 1;
example one(1) forbids 2;
SPEC
    cp -R src "$tmp/original"
    check widths >data.json
    record "$PWD" --examples data.json --out learned
    check widths-fit learned
    echo '[[1, 5], [2, 8], [3, 11], [10, 32]]' >small.json
    learn --examples small.json --out learned-small
    test -f learned-small/src/model.mkt
    "$driver" --package "$PWD" check
    refuse 'must belong to this package' --examples data.json --as model::predict --out rejected
    diff -r "$tmp/original" src
)
# The proposed example set differs from the selected interface. A
# review for just the final candidate cannot authorize the first trial.
pin=$(sed -n 's/^  "review_digest": "\([^"]*\)",.*/\1/p' scaled/learn.json)
test -n "$pin"
refuse 'reviewed specification' --examples scale.json --as scale::up --expect-review "$pin" --out rejected
grep -Fq 'differs from' out
echo 'Standalone Learn command and evaluation passed'
