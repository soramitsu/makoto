#!/bin/sh
# Typed mode tables, record updates, readers, and linked calls. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/sha3
pin=$pins/sha3.pin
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
check 0 source-archive-v10 "$src" "$pin"
grep -q '^total 435 .* sponge_tables 4 sponge_fields 21 sponge_updates 7 sponge_reads 6 sponge_finish 9 sponge_examples 2 sponge_closed 4 sponge_sequence 1 open 0$' "$tmp/out"
check 2 source-archive-v10 "$src"
check 2 source-archive-v10 "$src" "$pin" extra
check 1 source-archive-v9 "$src" "$pin"
sed 's@archive/10 archive-coverage-v161@archive/9 archive-coverage-v160@' "$pin" >"$tmp/old"
check 1 source-archive-v9 "$src" "$tmp/old"
source_id=c189b94e5ec435b5f3e321d60894b74d07e92fd86de1fc8f2fbab8659896e9ca
archive=1f24b61a46d38945d791c39aa7b3332ca0e40bc7b91e5e5d5d01d6609f9765e1
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/10@archive/010@' \
    's/v161/v160/' 's/v161/v0161/' 's/ 435$/ 96/' 's/ 435$/ 0435/' 's/ 435$/ 0/' \
    's/ 435$/ 18446744073709551616/' 's/ 435$/ 435 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v10 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v10 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
cp -Rp "$pins/keccak" "$tmp/keccak"
# Imported source content also belongs to the trusted closure.
sed 's/0xf1258f7940e1dde7/0xf1258f7940e1dde6/' "$pins/keccak/src/keccak.mkt" >"$tmp/keccak/src/keccak.mkt"
check 1 source-archive-v10 "$tmp/edit" "$pin"
cp "$pins/keccak/src/keccak.mkt" "$tmp/keccak/src/keccak.mkt"
check 0 source-archive-v10 "$tmp/edit" "$pin"
edit() {
    file=src/sha3$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v10 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/sha3-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v10 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open sha3::$5" "$tmp/out"
    else
        grep -q '^total 435 .* open 0$' "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit width '' 's/Sha3_256 => 32,/Sha3_256 => 31,/' 3 'width#s8.postcondition.1'
edit wildcard '' 's/_ => 0x06,/_ => 0x07,/' 3 'suffix#s5.postcondition.1'
edit slice '' 's/135, 134);/135, 135);/' 3 'ranges_absorb_across_rate_boundaries_and_refuse_bad_extents#s34.assert.1'
edit outside '' 's/0, 278);/0, 277);/' 3 'ranges_absorb_across_rate_boundaries_and_refuse_bad_extents#s34.assert.1'
edit empty '' 's/let b = update_range(.*135, 135);/let b = update_range(\&mut state, \&bytes, 135, 134);/' 3 'ranges_absorb_across_rate_boundaries_and_refuse_bad_extents#s34.assert.1'
edit caller '' 's/let mut actual = \[0u8; 32\]/let mut actual = [0u8; 31]/' 3 'ranges_absorb_across_rate_boundaries_and_refuse_bad_extents#s34.assert.1'
edit reader '' 's/let fixed = new(Algorithm::Sha3_256);/let fixed = new(Algorithm::Shake256);/' 3 'shake_reader_squeezes_across_blocks#s12.assert.1'
edit length '.spec' 's/\[7u8; 31\]/[7u8; 32]/g' 3 '@example11#d.example.2'
edit write '' 's/stream.offset = pos;/stream.offset = 0;/' 3 'read#s71.postcondition.3'
edit shift '' 's/first + i) % 8/first + i) % 7/' 3 'read#s25.invariant_preserved.2'
edit changed '' 's/135, 134);/135, 132);/; s/0, 278);/0, 280);/; s/0xa5u8; 31/0xb3u8; 33/' 0 ''
edit other '.spec' 's/\[7u8; 31\]/[19u8; 33]/g; s/Algorithm::Shake128, lanes/Algorithm::Shake256, lanes/g' 0 ''

# A computed default adds an overflow goal and changes the suffix
# proof. The full inventory must match and the claim must stay open.
sed 's/_ => 0x06,/_ => 0x06u8 + 0,/' "$src/src/sha3.mkt" >"$tmp/edit/src/sha3.mkt"
sed -n 's/^unsupported //p' "$pins/sha3-control-pins" >"$tmp/rebound"
check 3 source-archive-v10 "$tmp/edit" "$tmp/rebound"
grep -Fq 'open sha3::suffix#s5.postcondition.1' "$tmp/out"
grep -q '^total 436 .* open 1$' "$tmp/out"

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

inductive m_demo.T_Mode where
  | v_Small | v_Medium | v_Large
deriving DecidableEq
instance : Inhabited MakotoPkg.m_demo.T_Mode := ⟨MakotoPkg.m_demo.T_Mode.v_Small⟩

structure m_demo.T_Box where
  f_algorithm : MakotoPkg.m_demo.T_Mode
  f_lanes : List Int
  f_offset : Int
deriving DecidableEq

def m_demo.sf_bound (x0_selection : MakotoPkg.m_demo.T_Mode) : Int :=
  match x0_selection with | MakotoPkg.m_demo.T_Mode.v_Medium => (56 : Int) | _ => (61 : Int)

def m_demo.sf_ready (x0_state : MakotoPkg.m_demo.T_Box) : Prop :=
  x0_state.f_offset < (MakotoPkg.m_demo.sf_bound x0_state.f_algorithm)

end
end MakotoPkg
'
claim='∀ (x0_state : MakotoPkg.m_demo.T_Box) (t0_0 : Int) (t1_0 : MakotoPkg.m_demo.T_Mode) (cr2 : Int) (t2_0 : Int) (t3_0 : Bool),
  (h1 : t0_0 = x0_state.f_offset) →
  (h2 : t1_0 = x0_state.f_algorithm) →
  (h3 : cr2 = (MakotoPkg.m_demo.sf_bound t1_0)) →
  (h4 : t2_0 = cr2) →
  (h5 : t3_0 = (decide (t0_0 ≥ t2_0))) →
  (h6 : t3_0 = false) →
  MakotoPkg.m_demo.sf_ready x0_state'
sample() {
    printf '%s\000demo::check#s7.postcondition.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v161 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* sponge_finish 1 .* open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v160 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/t1_0 : MakotoPkg.m_demo.T_Mode/t1_0 : Int/' 's/t3_0 : Bool/t3_0 : Int/' \
    '2d' '3d' '4d' '5d' '6d' '7d' 's/t3_0 = false/t3_0 = true/' \
    's/≥/>/' 's/t2_0 = cr2/cr2 = cr2/' 's/sf_bound t1_0/sf_bogus t1_0/'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/f_offset : Int/f_offset : Bool/' 's/56 : Int/169 : Int/' 's/61 : Int/0 : Int/' \
    's/ | _ => (61 : Int)//' 's/v_Medium =>/v_Other =>/' 's/v_Medium =>/v_Medium => (12 : Int) | MakotoPkg.m_demo.T_Mode.v_Medium =>/' \
    's/61 : Int)/61 : Int) | MakotoPkg.m_demo.T_Mode.v_Large => (42 : Int)/' \
    's/x0_state.f_offset </x0_state.f_offset >/' 's/def m_demo.sf_ready/def m_demo.sf_old/' \
    's/m_demo.sf_bound x0_state/m_demo.sf_imposter x0_state/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    test "$changed
" != "$defs"
    sample 3 "$changed
" "$claim"
done
echo 'Verified 435 linked SHA-3 and Keccak statements on three valid sources. All ten repinned faulty packages were refused.'
