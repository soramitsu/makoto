#!/bin/sh
# Functional byte operations. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/subtle
pin=$pins/subtle.pin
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
check 0 source-archive-v5 "$src" "$pin"
grep -q '^total 66 .* byte_results 4 byte_relations 8 open 0$' "$tmp/out"
check 2 source-archive-v5 "$src"
check 2 source-archive-v5 "$src" "$pin" extra
check 1 source-archive-v4 "$src" "$pin"
sed 's@archive/5 archive-coverage-v156@archive/4 archive-coverage-v155@' "$pin" >"$tmp/old"
check 1 source-archive-v4 "$src" "$tmp/old"
source_id=64501d24428f02628881263470522d78661fb32b0ed424037020fdbeec171e81
archive=68c04f6da212abd1a291fe6ea5ba020af72145ad54817393af1fefbb05e99618
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/5@archive/05@' \
    's/v156/v155/' 's/v156/v0156/' 's/ 66$/ 96/' 's/ 66$/ 066/' 's/ 66$/ 0/' \
    's/ 66$/ 18446744073709551616/' 's/ 66$/ 66 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v5 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v5 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
edit() {
    file=src/subtle$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v5 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/subtle-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v5 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open subtle::$5" "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit branch '' 's/if a\.len() != b\.len() { return Choice { value: 0 }; }/if a.len() != b.len() { return Choice { value: 1 }; }/' 3 'equal#s5.postcondition.1'
edit boundary '' 's/if a_start > a\.len()/if a_start >= a.len()/' 3 'equal_range#s9.postcondition.1'
edit fold '' 's/difference |= a\[a_start + i\] \^ b\[b_start + i\];/difference |= a[a_start + i] ^ a[a_start + i];/' 3 'equal_range#s24.invariant_preserved.2'
edit exit '' 's/byte_equal(difference, 0)/byte_equal(difference, 1)/' 3 'equal_range#s40.postcondition.1'
edit select '' 's/let mask = 0u8 -% c\.value;/let mask = 1u8 -% c.value;/' 3 'select_byte#s5.postcondition.1'
edit constant '' 's/Choice { value: nonzero \^ 1 }/Choice { value: nonzero ^ 0 }/' 3 'byte_equal#s6.postcondition.1'
edit selector '.spec' 's/example select_byte(17, 29, YES) == 29;/example select_byte(17, 29, YES) == 17;/' 3 '@example11#d.example.2'
edit guard '.spec' 's/example byte_equal(255, 127) != YES;/example byte_equal(255, 127) == YES;/' 3 '@example6#d.example.2'
edit sample '' 's/assert a == 0x55 && b == 0xaa;/assert a == 0xaa \&\& b == 0x55;/' 3 'byte_choices_select_exactly_one_operand#s8.assert.1'
edit call '' 's/    assert sub && !short/    assert sub \&\& short/' 3 'equality_visits_whole_ranges_and_checks_public_extents#s26.assert.1'
edit definition '.spec' 's/(a\[at + n - 1\] \^ b\[bt + n - 1\])/(a[at + n - 1] ^ a[at + n - 1])/' 3 'equal_range#s24.invariant_preserved.2'
edit variant '.spec' 's/example select_byte(17, 29, YES) == 29;/example select_byte(7, 13, YES) == 13;/' 0 ''
edit rename '' 's/let ok = reveal(v); assert !ok;/let ready = reveal(v); assert !ready;/' 0 ''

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

structure m_sample.T_Badge where
  f_tag : Int
deriving DecidableEq

end
end MakotoPkg
'
claim='∀ (cr7 : MakotoPkg.m_sample.T_Badge) (x1_obj : MakotoPkg.m_sample.T_Badge),
  (h1 : cr7.f_tag = (Makoto.bxor (8 : Nat) false (((0 : Int) - (257 : Int)) % (256 : Int)) (4 : Int))) →
  (h2 : x1_obj = cr7) →
  x1_obj.f_tag = (251 : Int)'
sample() {
    printf '%s\000sample::value#s1.assert.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v156 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* byte_results 1 byte_relations 0 open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v155 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/(251 : Int)/(255 : Int)/' 's/(257 : Int)/(0 : Int)/' \
    's/(257 : Int)/(18446744073709551616 : Int)/' 's/(257 : Int)/(-1 : Int)/' \
    's/% (256 : Int)/% (257 : Int)/' 's/(0 : Int) - /(1 : Int) - /' \
    's/(8 : Nat) false/(8 : Nat) true/' 's/(8 : Nat)/(0 : Nat)/' \
    's/(8 : Nat)/(7 : Nat)/' 's/cr7\.f_tag =/cr7.f_missing =/' \
    's/x1_obj\.f_tag/x1_obj.f_extra/' '2d' '3d' 's/x1_obj = cr7/x1_obj = x1_obj/' \
    's/x1_obj = cr7/False → x1_obj = cr7/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/f_tag : Int/f_tag : Bool/' 's/f_tag : Int/f_other : Int/' \
    's/structure m_sample/structure m_other/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    sample 3 "$changed
" "$claim"
done
echo 'Verified 66 byte-operation statements and 2 other valid sources. All 11 repinned faulty packages were refused.'
