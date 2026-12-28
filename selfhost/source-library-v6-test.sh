#!/bin/sh
# Exercise each proof on fresh inputs and derive both versions of a
# two-package closure, including a freshly pinned false pair of tests.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/hmac-closure
pin=$pins/hmac.pin
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
check() {
    expected=$1
    shift
    code=0
    "$bin" "$@" >"$tmp/out" 2>"$tmp/log" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/out" "$tmp/log" >&2
        echo "Unexpected status $code for $*" >&2
        exit 1
    fi
    if [ "$code" = 1 ] || [ "$code" = 2 ]; then test ! -s "$tmp/out"; fi
    if [ "$code" = 3 ]; then grep -q '^open ' "$tmp/out"; fi
}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}

# The equality proof must use both directions of the invariant, all
# elements of the lists, the guard at exit and length agreement.
defs='import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

end
end MakotoPkg
'
claim='∀ (x0_a : List Int) (x0_b : List Int) (x0_pos : Int) (x0_sum : Int) (t4_0 : Int) (t5_0 : Bool) (t6_0 : Bool),
  (h1 : (x0_pos ≤ (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_b))) →
  (h2 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < x0_pos)) → ((x0_sum = (0 : Int)) → ((Makoto.Seq.get x0_a b0_j) = (Makoto.Seq.get x0_b b0_j)))) →
  (h3 : (x0_a = x0_b) → (x0_sum = (0 : Int))) →
  (h4 : t4_0 = (Makoto.Seq.len x0_a)) →
  (h5 : t5_0 = (decide (x0_pos < t4_0))) →
  (h6 : t5_0 = false) →
  (h7 : t6_0 = (decide (x0_sum = (0 : Int)))) →
  (t6_0 = true) ↔ (x0_a = x0_b)'
sample() {
    printf '%s\000sample::test#s8.assert.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v157 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* linked_terms 1 linked_returns 0 open 0$' "$tmp/out"; fi
}
mutate() {
    for change do
        changed=$(printf '%s\n' "$claim" | sed "$change")
        test "$changed" != "$claim"
        sample 3 "$defs" "$changed"
    done
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v156 "$tmp/sample" "$(digest "$tmp/sample")"
check 1 archive-coverage-v157 "$tmp/sample" "$(digest "$pin")"
mutate '2d' '3d' '4d' '5d' '6d' '7d' '8d' \
    '2s/x0_b/x0_a/' '3s/x0_b/x0_a/' '3s/b0_j < x0_pos/b0_j < (0 : Int)/' \
    '6s/x0_pos < t4_0/t4_0 < x0_pos/' '7s/false/true/' '8s/(0 : Int)/(1 : Int)/'

# Test a second structure and different selectors. The definition
# symbols are opaque here. Both comparisons require exact argument order.
defs='import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

structure m_sample.T_Box where
  f_left : List Int
  f_right : List Int
deriving DecidableEq

def m_sample.sf_extract (x0_input : MakotoPkg.m_sample.T_Box) : List Int :=
  x0_input.f_left

end
end MakotoPkg
'
claim='∀ (x1_box : MakotoPkg.m_sample.T_Box) (x2_box : MakotoPkg.m_sample.T_Box) (x2_bytes : List Int) (cr0 : List Int) (t0_0 : List Int) (x1_copy : List Int) (cr2 : Bool) (t4_0 : Bool),
  (h1 : cr0 = (MakotoPkg.m_sample.sf_extract x1_box)) →
  (h2 : t0_0 = cr0) →
  (h3 : x1_copy = t0_0) →
  (h4 : (cr2 = true) ↔ (x1_copy = x2_bytes)) →
  (h5 : t4_0 = cr2) →
  (t4_0 = true) ↔ (x2_bytes = (MakotoPkg.m_sample.sf_extract x1_box))'
sample 0 "$defs" "$claim"
mutate '2s/x1_box/x2_box/' '3d' '4d' '5s/↔/→/' '5s/x1_copy/x2_bytes/' '6d' '7s/true/false/' '7s/sf_extract/sf_copy/'
echo 'Verified the new comparison proofs and all 21 negative statement controls.'

# Pin fields are mandatory and canonical even for a multi-package input.
check 2 source-archive-v6 "$src/hmac"
check 2 source-archive-v6 "$src/hmac" "$pin" extra
check 1 source-archive-v5 "$src/hmac" "$pin"
for change in 's@archive/6@archive/06@' 's/v157/v156/' 's/v157/v0157/' \
    's/ 804$/ 0804/' 's/ 804$/ 0/' 's/ 804$/ 804 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v6 "$src/hmac" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v6 "$src/hmac" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
printf '\n' >>"$tmp/edit/sha2/src/sha2.spec.mkt"
check 1 source-archive-v6 "$tmp/edit/hmac" "$pin"
cp "$src/sha2/src/sha2.spec.mkt" "$tmp/edit/sha2/src/sha2.spec.mkt"
mv "$tmp/edit/sha2" "$tmp/missing"
check 1 source-archive-v6 "$tmp/edit/hmac" "$pin"
mv "$tmp/missing" "$tmp/edit/sha2"
sed -e 's/assert accepted;/assert !accepted;/' \
    -e 's/assert accepted && !refused && !truncated;/assert accepted \&\& refused \&\& !truncated;/' \
    "$src/hmac/src/hmac.mkt" >"$tmp/edit/hmac/src/hmac.mkt"
check 1 source-archive-v6 "$tmp/edit/hmac" "$pin"
check 1 source-archive-v6 "$src/hmac" "$pins/hmac-false.pin"
echo 'Rejected changed source and dependency bytes, a missing dependency, and noncanonical pins.'

# Both full runs include all dependencies and generate every statement
# from source again. The second pair of assertions has its own genuine
# source and inventory pin. The implementation is identical.
check 0 source-archive-v6 "$src/hmac" "$pin"
grep -q '^total 804 .* linked_terms 14 linked_returns 3 open 0$' "$tmp/out"
check 3 source-archive-v6 "$tmp/edit/hmac" "$pins/hmac-false.pin"
grep -q '^total 804 .* open 2$' "$tmp/out"
grep -Fqx 'open hmac::one_shot_tag_verifies_against_stream#s9.assert.1' "$tmp/out"
grep -Fqx 'open hmac::verify_refuses_altered_and_short_tags#s20.assert.1' "$tmp/out"
echo 'Verified 804 linked statements from the catalog sources. Both repinned false assertions remained open.'
