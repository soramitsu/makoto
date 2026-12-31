#!/bin/sh
# Linked word operations, byte ranges and concrete transfer traces. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/bytes
pin=$pins/bytes.pin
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
check 0 source-archive-v12 "$src" "$pin"
grep -q '^total 441 .* region_shapes 6 region_copies 7 region_words 5 region_trace 30 open 0$' "$tmp/out"
check 2 source-archive-v12 "$src"
check 2 source-archive-v12 "$src" "$pin" extra
check 1 source-archive-v11 "$src" "$pin"
sed 's@archive/12 archive-coverage-v163@archive/11 archive-coverage-v162@' "$pin" >"$tmp/old"
check 1 source-archive-v11 "$src" "$tmp/old"
source_id=5d7dd9080594d7624d558ee97a9532b5807b82f0a357875e27caa929a9c89e9f
archive=833b9f21a9f1351cb086134f7714406784d6869ebe07c9c76507c1772da6edc4
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/12@archive/012@' \
    's/v163/v162/' 's/v163/v0163/' 's/ 441$/ 96/' 's/ 441$/ 0441/' 's/ 441$/ 0/' \
    's/ 441$/ 18446744073709551616/' 's/ 441$/ 441 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v12 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v12 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
cp -Rp "$pins/byteorder" "$tmp/byteorder"
# Imported source content also belongs to the trusted closure.
printf '\n// changed import\n' >>"$tmp/byteorder/src/byteorder.mkt"
check 1 source-archive-v12 "$tmp/edit" "$pin"
cp "$pins/byteorder/src/byteorder.mkt" "$tmp/byteorder/src/byteorder.mkt"
check 0 source-archive-v12 "$tmp/edit" "$pin"
edit() {
    file=src/bytes$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v12 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/bytes-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v12 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open bytes::$5" "$tmp/out"
    else
        grep -q '^total 441 .* open 0$' "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit lemma '.proof' 's/Endian::Little) == 0;/Endian::Little) == 1;/' 3 'little_pair#s0.assert.1'
edit offset '' 's/storage\[i\] = storage\[buf.start + i\]/storage[i] = storage[i]/' 3 'compact#s13.invariant_preserved.3'
edit input '' 's/out\[i\] = storage\[buf.start + i\]/out[i] = storage[i]/' 3 'try_copy_to_slice#s14.invariant_preserved.3'
edit order '' 's/let first = \[0u8, 4, 10\]/let first = [4u8, 0, 10]/' 3 'partial_frame_can_be_retried_without_consuming_the_prefix#s12.assert.1'
edit moved '' 's/storage\[0\] == 99/storage[0] == 98/' 3 'partial_frame_can_be_retried_without_consuming_the_prefix#s31.assert.1'
edit width '' 's/8, Endian::Little);/2, Endian::Little);/' 3 'overlapping_compaction_and_bounded_writes#s23.assert.1'
edit copied '' 's/0xcd, 0xab/0xab, 0xcd/' 3 'overlapping_compaction_and_bounded_writes#s33.assert.1'
edit tail '' 's/zero == Some(Span { start: 1, end: 1 })/zero == Some(Span { start: 1, end: 2 })/' 3 'inconsistent_backing_storage_and_invalid_ranges_fail#s24.assert.1'
edit write '' 's/let mut small = \[9u8; 1\]/let mut small = [9u8; 3]/' 3 'inconsistent_backing_storage_and_invalid_ranges_fail#s20.assert.1'
edit changed '' 's/0xabcd/0x1278/g; s/0xcd, 0xab/0x78, 0x12/; s/13, 99/13, 86/; s/\[0\] == 99/[0] == 86/' 0 ''
edit limits '' 's/usize::MAX/902/g; s/1u8, 2, 3, 4, 5/50u8, 2, 3, 4, 5/; s/255u8; 5/67u8; 5/g' 0 ''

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

structure m_demo.T_Cursor where
  f_start : Int
  f_end : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_demo.T_Cursor :=
  ⟨({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_demo.T_Cursor)⟩

end
end MakotoPkg
'
claim='∀ (x0_buf : MakotoPkg.m_demo.T_Cursor) (x0_length : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Int) (t5_0 : Int) (x1_buf : MakotoPkg.m_demo.T_Cursor) (x2_buf : MakotoPkg.m_demo.T_Cursor),
  (h1 : t0_0 = x0_buf.f_end) →
  (h2 : t1_0 = x0_buf.f_start) →
  (h3 : t2_0 = (t0_0 - t1_0)) →
  (h4 : t3_0 = (decide (x0_length < t2_0))) →
  (h5 : (t3_0 = true) → (t4_0 = x0_buf.f_start)) →
  (h6 : (t3_0 = true) → (t5_0 = (t4_0 + x0_length))) →
  (h7 : (t3_0 = true) → (x1_buf = ({ x0_buf with f_end := t5_0 }))) →
  (h8 : (t3_0 = true) → (x2_buf = x1_buf)) →
  (h9 : (t3_0 = false) → (x2_buf = x0_buf)) →
  x2_buf.f_end = (if x0_length < (x0_buf.f_end - x0_buf.f_start) then (x0_buf.f_start + x0_length) else x0_buf.f_end)'
sample() {
    printf '%s\000demo::check#s7.postcondition.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v163 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* region_shapes 1 .* open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v162 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/t3_0 : Bool/t3_0 : Int/' 's/t4_0 : Int/t4_0 : Bool/' \
    '2d' '3d' '4d' '5d' '6d' '7d' '8d' '9d' '10d' 's/t3_0 = false/t3_0 = true/' \
    's/decide (x0_length </decide (x0_length >/' 's/f_end :=/f_start :=/' \
    's/t5_0 = (t4_0 +/t5_0 = (t4_0 -/' 's/x2_buf = x1_buf/x2_buf = x0_buf/' \
    's/x2_buf.f_end/x2_buf.f_start/' 's/else x0_buf.f_end/else x0_buf.f_start/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/f_start : Int/f_start : Bool/' 's/f_end : Int/f_end : Bool/' 's/f_end : Int/f_extra : Int/' \
    's/T_Cursor where/T_Copy where/' 's/DecidableEq/Unknown/'; do
    changed=$(printf '%s\n' "$defs" | sed "$change")
    test "$changed" != "$defs"
    sample 3 "$changed" "$claim"
done
echo 'Verified 441 linked bytes and byteorder statements. Two valid edits passed and nine faulty edits were refused.'
