#!/bin/sh
# Signed reads, writes, and direct recursion. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/byteorder
pin=$pins/byteorder.pin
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
check 0 source-archive-v8 "$src" "$pin"
grep -q '^total 184 .* width_origins 18 width_reads 16 width_writes 11 width_literals 8 open 0$' "$tmp/out"
check 2 source-archive-v8 "$src"
check 2 source-archive-v8 "$src" "$pin" extra
check 1 source-archive-v7 "$src" "$pin"
sed 's@archive/8 archive-coverage-v159@archive/7 archive-coverage-v158@' "$pin" >"$tmp/old"
check 1 source-archive-v7 "$src" "$tmp/old"
source_id=17997598ffa6d8cb6344a59450744db34a6b7e221241d5e3215d790491873d9f
archive=9126481dc290157f3dd466c5d579d3d80af886cebe4e2030a2d5e103641a3ae1
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/8@archive/08@' \
    's/v159/v158/' 's/v159/v0159/' 's/ 184$/ 96/' 's/ 184$/ 0184/' 's/ 184$/ 0/' \
    's/ 184$/ 18446744073709551616/' 's/ 184$/ 184 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v8 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v8 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
edit() {
    file=src/byteorder$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v8 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/byteorder-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v8 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open byteorder::$5" "$tmp/out"
    else
        grep -q '^total 184 .* open 0$' "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit bound '' 's/if width == 1 {/if width == 2 {/' 3 'mask#s28.postcondition.1'
edit radix '' 's/value = value \* 256/value = value * 255/' 3 'read_uint#s8.invariant_preserved.2'
edit measure '' 's/decreases width - k/decreases k/' 3 'put_little#s11.termination.1'
edit negative '' 's/Some(-((mask(width) - bits) as i64) - 1)/Some(-((mask(width) - bits) as i64) - 2)/' 3 'read_int#s11.overflow.1'
edit offset '' 's/{ width - 1 - i }/{ width - 0 - i }/' 3 'read_uint#s8.invariant_preserved.3'
edit write '' 's/width, rest \/ 256);/width, rest \/ 257);/' 3 'put_little#s14.postcondition.1'
edit sample '' 's/assert n == Some(-8388608)/assert n == Some(-8388607)/' 3 'signed_extremes_and_offset#s11.assert.1'
edit order '' 's/let reversed = read_uint(\&bytes, 1, 4, 3, Endian::Little);/let reversed = read_uint(\&bytes, 1, 4, 3, Endian::Big);/' 3 'signed_extremes_and_offset#s11.assert.1'
edit power '.spec' 's/^        18446744073709551616$/        18446744073709551615/' 3 'modulus_step#d.lemma.1'
edit signed '.spec' 's/Some(-257i64)/Some(-258i64)/' 3 '@example3#d.example.2'
edit result '.spec' 's/=> \[255u8, 254\]/=> [255u8, 253]/' 3 '@example7#d.example.2'
edit lemma '.proof' 's/requires 1 <= w <= 8/requires 0 <= w <= 8/' 3 'modulus_step#d.spec_wf.2'
edit variant '.spec' 's/\[255u8, 254\], 0, 2, 2, Endian::Little) == Some(-257i64)/[254u8, 254], 0, 2, 2, Endian::Little) == Some(-258i64)/' 0 ''
edit rename '' 's/\(let \)limit = half(width);/\1ceiling = half(width);/; s/ >= limit {/ >= ceiling {/' 0 ''
# Valid in the full language, this nested metric is outside the source profile.
sed 's/decreases width - k/decreases width - k - 0/' "$src/src/byteorder.mkt" >"$tmp/edit/src/byteorder.mkt"
sed -n 's/^unsupported //p' "$pins/byteorder-control-pins" >"$tmp/rebound"
check 1 source-archive-v8 "$tmp/edit" "$tmp/rebound"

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

def m_sample.sf_scale (x0_side : Int) : Int :=
  if x0_side = (0 : Int) then (1 : Int) else (if x0_side = (1 : Int) then (256 : Int) else (if x0_side = (2 : Int) then (65536 : Int) else (if x0_side = (3 : Int) then (16777216 : Int) else (if x0_side = (4 : Int) then (4294967296 : Int) else (if x0_side = (5 : Int) then (1099511627776 : Int) else (if x0_side = (6 : Int) then (281474976710656 : Int) else (if x0_side = (7 : Int) then (72057594037927936 : Int) else (18446744073709551616 : Int))))))))

end
end MakotoPkg
'
claim='∀ (x0_width : Int),
  (h1 : ((1 : Int) ≤ x0_width) ∧ (x0_width ≤ (8 : Int))) →
  (MakotoPkg.m_sample.sf_scale x0_width) = ((256 : Int) * (MakotoPkg.m_sample.sf_scale (x0_width - (1 : Int))))'
sample() {
    printf '%s\000sample::step#d.lemma.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v159 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* width_origins 1 width_reads 0 width_writes 0 width_literals 0 open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v158 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/(8 : Int)/(9 : Int)/' 's/(256 : Int)/(255 : Int)/' '2d' \
    's/x0_width : Int/x0_width : Bool/' 's/x0_width -/x0_width +/' \
    's/((1 : Int)/((0 : Int)/' 's/(x0_width - (1 : Int))/(x0_width - (2 : Int))/' \
    's/scale x0_width/scale x0_else/' 's/(8 : Int)/(18446744073709551616 : Int)/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/18446744073709551616/18446744073709551615/' \
    's/18446744073709551616/0/' 's/1099511627776/1099511627777/' \
    's/if x0_side = (7/if x0_side = (8/' 's/def m_sample/def m_unknown/' \
    's/x0_side : Int/x0_side : Bool/' 's/65536 : Int/65536 : Nat/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    sample 3 "$changed
" "$claim"
done
echo 'Verified 184 Byteorder statements on three valid sources. All twelve repinned faulty packages were refused.'
