#!/bin/sh
# Byte-vector contracts and source closure tests for the current catalog.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/arrayvec
pin=$pins/arrayvec.pin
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

check 0 source-archive-v11 "$src" "$pin"
grep -q '^total 96 .* storage_ranges 8 storage_traces 3 open 0$' "$tmp/out"
check 0 source-archive-v11 "$pins/adler2" "$pins/adler2-v11.pin"
grep -q '^total 69 .* storage_ranges 0 storage_traces 0 open 0$' "$tmp/out"
check 2 source-archive-v11 "$src"
check 2 source-archive-v11 "$src" "$pin" extra
check 1 source-archive-v10 "$src" "$pin"
sed 's@archive/11 archive-coverage-v162@archive/10 archive-coverage-v161@' "$pin" >"$tmp/old"
check 3 source-archive-v10 "$src" "$tmp/old"
grep -q '^total 96 .* open 11$' "$tmp/out"
check 1 source-archive-v11 "$src" "$pins/adler2-v11.pin"
check 1 source-archive-v11 "$pins/adler2" "$pin"
for change in 's@archive/11@archive/011@' 's@archive/11@archive/1@' 's/v162/v161/' 's/v162/v0162/' \
    's/ 96$/ 69/' 's/ 96$/ 096/' 's/ 96$/ 0/' 's/ 96$/ 18446744073709551616/' 's/ 96$/ 96 more/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v11 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v11 "$src" "$tmp/bad"
for root in arrayvec adler2; do
    cp -Rp "$pins/$root" "$tmp/$root"
done
edit() {
    file=src/$2.mkt
    sed "$3" "$pins/$2/$file" >"$tmp/$2/$file"
    original="$pins/$2.pin"
    if [ "$2" = adler2 ]; then original="$pins/adler2-v11.pin"; fi
    check 1 source-archive-v11 "$tmp/$2" "$original"
    sed -n "s/^$1 //p" "$pins/vector-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v11 "$tmp/$2" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open $5" "$tmp/out"
    else
        grep -q '^total 96 .* open 0$' "$tmp/out"
    fi
    cp "$pins/$2/$file" "$tmp/$2/$file"
}
edit bytes arrayvec 's/21u8, 22, 23/21u8, 22, 25/' 3 'arrayvec::capacity_and_initialized_prefix#s14.assert.1'
edit size arrayvec 's/kept == 2/kept == 1/' 3 'arrayvec::capacity_and_initialized_prefix#s23.assert.1'
edit tail arrayvec 's/Some(23u8)/Some(22u8)/' 3 'arrayvec::capacity_and_initialized_prefix#s23.assert.1'
edit capacity arrayvec 's/let mut oversized = new(4)/let mut oversized = new(3)/' 3 'arrayvec::failed_ranges_leave_the_vector_unchanged#s18.assert.1'
edit last arrayvec 's/usize::MAX, 0/2, 0/' 3 'arrayvec::failed_ranges_leave_the_vector_unchanged#s18.assert.1'
edit range arrayvec 's/src\[start + i\]/src[i]/' 3 'arrayvec::try_extend_from_slice#s30.invariant_preserved.2'
edit append arrayvec 's/dst\[v.count\] = byte;/dst[v.count] = 0;/' 3 'arrayvec::try_push#s17.postcondition.5'
edit pop arrayvec 's/Some(dst\[v.count\])/Some(0u8)/' 3 'arrayvec::pop#s21.postcondition.1'
edit truncate arrayvec 's/if count < v.count/if count > v.count/' 3 'arrayvec::truncate#s4.postcondition.1'
edit fault adler2 's/packed % 65536 == a/packed % 65536 == b/' 3 'adler2::update#s23.assert.1'
edit changed arrayvec 's/21/32/g; s/23/45/g; s/17/73/g; s/19/62/g' 0 ''
edit limits arrayvec 's/usize::MAX/50/g; s/let mut oversized = new(4)/let mut oversized = new(6)/; s/truncate(\&mut v, 8)/truncate(\&mut v, 12)/' 0 ''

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

structure m_trial.T_Progress where
  f_count : Int
  f_capacity : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_trial.T_Progress :=
  ⟨({ f_count := (0 : Int), f_capacity := (0 : Int) } : MakotoPkg.m_trial.T_Progress)⟩

end
end MakotoPkg
'
claim='∀ (x0_item : MakotoPkg.m_trial.T_Progress) (x0_max : Int) (t0_0 : Int) (t1_0 : Bool) (x1_item : MakotoPkg.m_trial.T_Progress) (x2_item : MakotoPkg.m_trial.T_Progress),
  (h1 : t0_0 = x0_item.f_count) →
  (h2 : t1_0 = (decide (x0_max < t0_0))) →
  (h3 : (t1_0 = true) → (x1_item = ({ x0_item with f_count := x0_max }))) →
  (h4 : (t1_0 = true) → (x2_item = x1_item)) →
  (h5 : (t1_0 = false) → (x2_item = x0_item)) →
  x2_item.f_count = (if x0_max < x0_item.f_count then x0_max else x0_item.f_count)'

sample() {
    printf '%s\000trial::limit#s4.postcondition.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v162 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* storage_ranges 1 storage_traces 0 open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v161 "$tmp/sample" "$(digest "$tmp/sample")"
for change in '2d' '3d' '4d' '5d' '6d' 's/t1_0 : Bool/t1_0 : Int/' \
    's/x0_max : Int/x0_max : Bool/' 's/t1_0 = false/t1_0 = true/' \
    's/if x0_max </if x0_max >/' 's/t0_0 = x0_item.f_count/t0_0 = x0_item.f_capacity/' \
    's/with f_count :=/with f_capacity :=/' 's/then x0_max/then t0_0/' \
    's/x2_item = x1_item/x2_item = x0_item/' 's/x2_item.f_count/x2_item.f_capacity/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/f_count : Int/f_count : Bool/' 's/f_capacity : Int/f_count : Int/' \
    's/structure m_trial/structure m_missing/' 's/f_capacity : Int/f_length : Int/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    test "$changed
" != "$defs"
    sample 3 "$changed
" "$claim"
done
echo 'Verified 96 arrayvec and 69 adler2 statements. Two valid variants passed and ten faulty variants were refused.'
