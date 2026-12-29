#!/bin/sh
# Fixed arrays, loop transitions and closed word assertions. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/keccak
pin=$pins/keccak.pin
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
check 0 source-archive-v9 "$src" "$pin"
grep -q '^total 210 .* lane_shapes 6 lane_transitions 7 lane_literals 2 open 0$' "$tmp/out"
check 2 source-archive-v9 "$src"
check 2 source-archive-v9 "$src" "$pin" extra
check 1 source-archive-v8 "$src" "$pin"
sed 's@archive/9 archive-coverage-v160@archive/8 archive-coverage-v159@' "$pin" >"$tmp/old"
check 1 source-archive-v8 "$src" "$tmp/old"
source_id=2c3d4f51240c80ba36186501784b54129ca5b26b57b9478be3a08fe2cdbd75e6
archive=696a908034134f58e774e1c6b20cd0fee9aef8653ee9edcaed01e3371ba256ff
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/9@archive/09@' \
    's/v160/v159/' 's/v160/v0160/' 's/ 210$/ 96/' 's/ 210$/ 0210/' 's/ 210$/ 0/' \
    's/ 210$/ 18446744073709551616/' 's/ 210$/ 210 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v9 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v9 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
edit() {
    file=src/keccak$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v9 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/keccak-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v9 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open keccak::$5" "$tmp/out"
    else
        grep -q '^total 210 .* open 0$' "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit wrong_word '' 's/0xf1258f7940e1dde7/0xf1258f7940e1dde6/' 3 'zero_state_and_round_selection#s8.assert.1'
edit wrong_one '' 's/b\[1\] == 0;/b[1] == 1;/' 3 'zero_state_and_round_selection#s11.assert.1'
edit bounds '' 's/state\[24\] as%/state[25] as%/' 3 'round#s159.bounds.1'
edit position '' 's/state\[17\] as%/state[18] as%/' 3 'round#s164.postcondition.1'
edit wrong_range '' 's/invariant x <= 5/invariant x <= 4/' 3 'round#s2.invariant_preserved.1'
edit promise '' 's/assert ok;/assert !ok;/' 3 'f1600#s2.assert.1'
edit first '' 's/let first = 24 - rounds;/let first = 23 - rounds;/' 3 'p1600#s7.overflow.1'
edit admitted '.spec' 's/ensures result == (rounds <= 24)/ensures result == (rounds < 24)/' 3 'p1600#s18.postcondition.1'
edit other '' 's/a\[0\] == 0xf1258f7940e1dde7/a[1] == 0x84d5ccf933c0478a/; s/b\[1\] == 0;/b[24] == 0;/' 0 ''
edit renamed '' 's/let column =/let origin =/; s/(column +/(origin +/g; s/2 \* column/2 * origin/' 0 ''

# Valid in the full language. A repeated list with a computed operand
# lies outside this source profile. This is its genuine production pin.
sed 's/let mut a = \[0u64; 25\]/let mut a = [0u64 + 0; 25]/' "$src/src/keccak.mkt" >"$tmp/edit/src/keccak.mkt"
sed -n 's/^unsupported //p' "$pins/keccak-control-pins" >"$tmp/rebound"
check 1 source-archive-v9 "$tmp/edit" "$tmp/rebound"

digest() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
defs='import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_sample.sf_tilt (x0_bits : Int) (x0_shift : Int) : Int :=
  if x0_shift = (0 : Int) then x0_bits else (Makoto.bor (64 : Nat) false ((x0_bits * (Makoto.pow2 x0_shift)) % (18446744073709551616 : Int)) (x0_bits / (Makoto.pow2 (((64 : Int) - x0_shift) % (4294967296 : Int)))))

end
end MakotoPkg
'
claim='∀ (x0_bits : Int) (x0_shift : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Int) (t1_1 : Int) (t1_2 : Int),
  (h1 : ((0 : Int) ≤ x0_bits) ∧ (x0_bits ≤ (18446744073709551615 : Int))) →
  (h2 : ((0 : Int) ≤ x0_shift) ∧ (x0_shift ≤ (4294967295 : Int))) →
  (h3 : x0_shift < (64 : Int)) →
  (h4 : t0_0 = (decide (x0_shift = (0 : Int)))) →
  (h5 : (t0_0 = true) ∨ (t0_0 = false)) →
  (h6 : (t0_0 = true) → (t1_0 = x0_bits)) →
  (h7 : (t0_0 = true) → (((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int)))) →
  (h8 : (t0_0 = false) → (t2_0 = ((x0_bits * (Makoto.pow2 x0_shift)) % (18446744073709551616 : Int)))) →
  (h9 : (t0_0 = false) → (((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int)))) →
  (h10 : (t0_0 = false) → (t3_0 = ((64 : Int) - x0_shift))) →
  (h11 : (t0_0 = false) → (((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (4294967295 : Int)))) →
  (h12 : (t0_0 = false) → (t4_0 = (x0_bits / (Makoto.pow2 t3_0)))) →
  (h13 : (t0_0 = false) → (((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int)))) →
  (h14 : (t0_0 = false) → (t1_1 = (Makoto.bor (64 : Nat) false t2_0 t4_0))) →
  (h15 : (t0_0 = false) → (((0 : Int) ≤ t1_1) ∧ (t1_1 ≤ (18446744073709551615 : Int)))) →
  (h16 : (t0_0 = true) → (t1_2 = t1_0)) →
  (h17 : (t0_0 = false) → (t1_2 = t1_1)) →
  t1_2 = (MakotoPkg.m_sample.sf_tilt x0_bits x0_shift)'
sample() {
    printf '%s\000sample::tilt#s7.postcondition.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v160 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* lane_shapes 0 lane_transitions 1 lane_literals 0 open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v159 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/x0_shift : Int/x0_shift : Bool/' 's/t4_0 : Int/t4_0 : List Int/' \
    '4d' 's/t0_0 = (decide/t0_0 = (invalid/' 's/(t1_0 = x0_bits)/(t1_0 = x0_shift)/' \
    's/(t1_2 = t1_1)/(t1_2 = t1_0)/' 's/t2_0 t4_0/t2_0 t2_0/' \
    's/(64 : Int) - x0_shift/(64 : Int) + x0_shift/' \
    's/sf_tilt x0_bits/sf_tilt x0_shift/' 's/(Makoto.pow2 t3_0)/(Makoto.pow2 x0_shift)/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/4294967296 : Int/4294967295 : Int/' 's/Makoto.bor/Makoto.bxor/' \
    's/then x0_bits/then x0_shift/' 's/def m_sample/def m_unknown/' \
    's/18446744073709551616/18446744073709551615/' 's/x0_bits : Int/x0_bits : Bool/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    test "$changed
" != "$defs"
    sample 3 "$changed
" "$claim"
done
echo 'Verified 210 Keccak statements on three valid sources. All eight repinned faulty packages were refused.'
