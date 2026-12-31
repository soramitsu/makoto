#!/bin/sh
# The intrinsic status and writeback must both match the pinned source.
set -eu
export LC_ALL=C
derive=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run_check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/out" "$tmp/err" >&2
        echo "Unexpected status $code for $*" >&2
        exit 1
    fi
    if [ "$code" = 1 ] || [ "$code" = 2 ]; then test ! -s "$tmp/out"; fi
    if [ "$code" != 0 ] && [ "$#" -ge 3 ] && [ "$1" = source-model-v2 ]; then
        for action in --build --build-checked; do
            status=0
            "$derive" "$@" "$action" >"$tmp/rejected.c" 2>"$tmp/refusal" || status=$?
            test "$status" = "$code"
            test ! -s "$tmp/rejected.c"
            if [ "$code" = 3 ]; then
                grep '^open ' "$tmp/out" > "$tmp/open"
                grep '^open ' "$tmp/refusal" > "$tmp/unresolved"
                cmp "$tmp/open" "$tmp/unresolved"
            fi
        done
    fi
}
src=$pins/zeroize
pin=$pins/zeroize.pin
run_check 0 source-model-v2 "$src" "$pin"
grep -Fxq '9 source model obligations verified, including 0 checked weakenings.' "$tmp/out"
grep -q ' pointwise 1 open 0$' "$tmp/out"
run_check 2 source-model-v2 "$src"
run_check 2 source-model-v2 "$src" "$pin" extra
run_check 1 source-model-v1 "$src" "$pin"
sed 's@model/2 archive-coverage-v154@model/1 archive-coverage-v153@' "$pin" >"$tmp/old"
run_check 1 source-model-v1 "$src" "$tmp/old"

source_id=a92fd11fb28c0f37f126d602ea67eb2e06d7a20a5f944c386c865f63ca2b3918
archive=5a64987c91b3eeeb7ca05547f4610e37c11549fa7199bbcf4aa0cbedfe79fb23
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" "s/$archive/$source_id/2" \
    's@model/2@model/02@' 's/v154/v153/' 's/v154/v0154/' 's/ 9$/ 10/' \
    's/ 9$/ 09/' 's/ 9$/ 18446744073709551616/' 's/ 9$/ 9 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    run_check 1 source-model-v2 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
run_check 1 source-model-v2 "$src" "$tmp/bad"

# Recompute the source field for each rejected call form. Keep the old
# production fields to detect any silent reinterpretation as a real wipe.
cp -Rp "$src" "$tmp/changed"
impl=src/zeroize.mkt
refuse_call() {
    sed "$1" "$src/$impl" >"$tmp/changed/$impl"
    sed "s/$source_id/$2/" "$pin" >"$tmp/bad"
    run_check 1 source-model-v2 "$tmp/changed" "$tmp/bad"
}
refuse_call 's/os_wipe(\&mut data)/os_wipe(\&data)/' 45d5c5e1afed1719c9aecfaff40b6b81fdd3579a9ef08d5b4304abc787564a5e
refuse_call 's/data: \&mut /data: \&/' 795011741479e932a726dc64e096b33c3de8a9c26191281dc21b8b2170c7a640
refuse_call 's/\[u8\]/[u32]/' e5852d4253c1c78e6863468d4904967d0d42d83d99998c0f69d84ec54a957bd9
refuse_call 's/os_wipe/ffi::os_wipe/' 542217990394d2701707e424da548ad65e523c5e3d6feb20a1640b753848f0e9
refuse_call 's/    let status/    let data: i64 = 0;\
    let status/' 4e7e1682b1bf600941560a96ba5c2f9591f5e73b154b82b89e3d6ee0c76eadc9
cp "$src/$impl" "$tmp/changed/$impl"
spec=src/zeroize.spec.mkt
sed 's/data\[k\] == 0/data[k] == 1/' "$src/$spec" >"$tmp/changed/$spec"
run_check 1 source-model-v2 "$tmp/changed" "$pin"
run_check 3 source-model-v2 "$tmp/changed" "$pins/zeroize_false.pin"
grep -Fxq 'open zeroize::bytes#s2.postcondition.2' "$tmp/out"

# A constant other than zero and a chain of identities make the rule
# independent of both the intrinsic and all production names.
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$1")
    else
        hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
claim='∀ (x0_a : List Int) (x1_b : List Int) (x2_c : List Int),
  (h0 : ∀ j : Int, ((0 : Int) ≤ j) → ((j < (Makoto.Seq.len x0_a)) → ((Makoto.Seq.get x0_a j) = (91 : Int)))) →
  (h1 : x1_b = x0_a) →
  (h2 : x2_c = x1_b) →
  ∀ b7_pos : Int, (((0 : Int) ≤ b7_pos) ∧ (b7_pos < (Makoto.Seq.len x2_c))) → ((Makoto.Seq.get x2_c b7_pos) = (91 : Int))'
test_claim() {
    printf 'namespace MakotoPkg\nend MakotoPkg\n\000sample::prop#s1.assert.1\000%s\000' "$2" >"$tmp/sample"
    run_check "$1" archive-coverage-v154 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then
        grep -q '^total 1 .* pointwise 1 open 0$' "$tmp/out"
    else
        grep -Fxq 'open sample::prop#s1.assert.1' "$tmp/out"
    fi
}
test_claim 0 "$claim"
run_check 3 archive-coverage-v153 "$tmp/sample" "$(digest "$tmp/sample")"
bad_claim() {
    altered=$(printf '%s\n' "$claim" | sed "$1")
    test "$altered" != "$claim"
    test_claim 3 "$altered"
}
bad_claim '2s/91/17/'
bad_claim '2s/get x0_a j/get x0_a (2 : Int)/'
bad_claim '2s/len x0_a/len x1_bogus/'
bad_claim '2s/(0 : Int)/(1 : Int)/'
bad_claim '2s/≤/</'
bad_claim '2s/→/∧/'
bad_claim '2s/∀ j : Int/∀ x0_a : Int/'
bad_claim '1s/x1_b : List Int/x1_b : Int/'
bad_claim '1s/x0_a : List Int/x0_a : List Int) (x0_a : List Int/'
bad_claim '1s/∀/∀ (b7_pos : Int)/'
bad_claim '3d'
bad_claim '3s/x1_b = x0_a/x1_b = x2_c/'
bad_claim '3s/x1_b = x0_a/False → x1_b = x0_a/'
bad_claim '5s/∧/∨/'
bad_claim '5s/len x2_c/len x0_unrelated/'
bad_claim '5s/get x2_c b7_pos/get x2_c (0 : Int)/'
bad_claim 's/91/18446744073709551616/g'
echo 'Verified 9 host-contract statements. The changed postcondition and unsupported transports remained open.'
