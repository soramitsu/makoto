#!/bin/sh
# Conditional paths and vector contracts. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/base64
pin=$pins/base64.pin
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
check 0 source-archive-v7 "$src" "$pin"
grep -q '^total 378 .* vectors 24 vector_bounds 26 contracts 23 paths 4 open 0$' "$tmp/out"
check 2 source-archive-v7 "$src"
check 2 source-archive-v7 "$src" "$pin" extra
check 1 source-archive-v6 "$src" "$pin"
sed 's@archive/7 archive-coverage-v158@archive/6 archive-coverage-v157@' "$pin" >"$tmp/old"
check 1 source-archive-v6 "$src" "$tmp/old"
source_id=48c16e25625dbbe105878b5b192765fe1510eae9a222f6b03dbc7eabc11f869a
archive=3a5d0dc13fd4a580b9823eebb7f495124c4bac568f07c86b4c723ff36fe6aba1
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/7@archive/07@' \
    's/v158/v157/' 's/v158/v0158/' 's/ 378$/ 96/' 's/ 378$/ 0378/' 's/ 378$/ 0/' \
    's/ 378$/ 18446744073709551616/' 's/ 378$/ 378 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v7 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v7 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
edit() {
    file=src/base64$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v7 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/base64-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v7 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open base64::$5" "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit branch '' 's/c - 71/c - 70/' 3 'sextet#s45.postcondition.1'
edit bound '' 's/digits\[(a >> 2) as usize\]/digits[(a >> 1) as usize]/' 3 'encode_digit#s32.bounds.1'
edit contract '' 's/let last = n == 1;/let last = n == 2;/' 3 'valid_symbols#s2.invariant_preserved.2'
edit digit '' 's/} else if pos == 1 {/} else if pos == 0 {/' 3 'encode_digit#s70.postcondition.1'
edit count '' 's@if groups > (usize::MAX - tail) / 4@if groups > (usize::MAX - tail) / 3@' 3 'encoded_len#s18.overflow.1'
edit mask '' 's/((a & 3) << 6) | b/((a \& 7) << 5) | b/' 3 'decode_digit#s29.postcondition.1'
edit sample '' 's/let f_text = b"Zg==";/let f_text = b"ZA==";/' 3 'rfc4648_and_url_alphabet#s7.precondition.5'
edit definition '.spec' 's/(c - 71) as u8/(c - 70) as u8/' 3 'sextet#s45.postcondition.1'
edit assertion '' 's/assert encoded\[i\] == text\[i\];/assert encoded[i] != text[i];/' 3 'check_vector#s21.assert.1'
edit profile '' 's/let lengths_match = count == Some(text\.len())/let lengths_match = count == Some(raw.len())/' 3 'check_vector#s16.assert.1'
edit variant '' 's/let f = b"f";/let f = b"h";/; s/let f_text = b"Zg==";/let f_text = b"aA==";/' 0 ''
edit rename '' 's/let last = n == 1;/let final_digit = n == 1;/; s/if !valid_code(value, tail, last)/if !valid_code(value, tail, final_digit)/' 0 ''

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

inductive m_sample.T_Mode where
  | v_A | v_B
deriving DecidableEq
instance : Inhabited MakotoPkg.m_sample.T_Mode := ⟨MakotoPkg.m_sample.T_Mode.v_A⟩

def m_sample.sf_shift (x0_c : Int) (x0_m : MakotoPkg.m_sample.T_Mode) : Int :=
  if x0_c < (8 : Int) then (x0_c + (1 : Int)) else (x0_c - (1 : Int))

end
end MakotoPkg
'
claim='∀ (x0_c : Int) (x0_m : MakotoPkg.m_sample.T_Mode) (t0_0 : Bool) (t1_0 : Int) (t1_1 : Int) (t1_2 : Int),
  (h1 : t0_0 = (decide (x0_c < (8 : Int)))) →
  (h2 : (t0_0 = true) → (t1_0 = (x0_c + (1 : Int)))) →
  (h3 : (t0_0 = false) → (t1_1 = (x0_c - (1 : Int)))) →
  (h4 : (t0_0 = true) → (t1_2 = t1_0)) →
  (h5 : (t0_0 = false) → (t1_2 = t1_1)) →
  t1_2 = (MakotoPkg.m_sample.sf_shift x0_c x0_m)'
sample() {
    printf '%s\000sample::value#s1.assert.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v158 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* paths 1 open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v157 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/(8 : Int)/(9 : Int)/' 's/x0_c -/x0_c +/' '2d' '3d' '4d' '5d' '6d' \
    's/x0_c </x0_c >/' 's/t1_2 = t1_1/t1_2 = t1_0/' 's/t1_0 = (x0_c/t1_0 = (t1_0/' \
    '3s/true/false/' '4s/false/true/' '5s/true/false/' '6s/false/true/' \
    's/t0_0 : Bool/t0_0 : Int/' 's/t1_1 : Int/t1_1 : Bool/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/(8 : Int)/(7 : Int)/' 's/sf_shift/sf_roll/' \
    's/else (x0_c -/else (x0_c +/' 's/def m_sample/def m_else/' \
    's/x0_c : Int/x0_c : Bool/' 's/x0_m : MakotoPkg/x0_m : OtherPkg/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    sample 3 "$changed
" "$claim"
done
echo 'Verified 378 Base64 statements and two further valid packages. All ten repinned faulty packages were refused.'
