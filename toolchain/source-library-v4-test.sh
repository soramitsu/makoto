#!/bin/sh
# Functional byte serialization. Every negative source has a fresh
# source digest and a full independently generated statement identity.
set -eu
export LC_ALL=C
bin=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
src=$pins/ed25519
pin=$pins/ed25519-current.pin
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
check 0 source-archive-v4 "$src" "$pin"
grep -q '^total 97 .* fixed_fields 7 some_arrays 2 open 0$' "$tmp/out"
check 2 source-archive-v4 "$src"
check 2 source-archive-v4 "$src" "$pin" extra
check 1 source-archive-v3 "$src" "$pin"
sed 's@archive/4 archive-coverage-v155@archive/3 archive-coverage-v153@' "$pin" >"$tmp/old"
check 1 source-archive-v3 "$src" "$tmp/old"
source_id=c213a0faa604ccd276f0532de302290fa4093a16b4683e80cfdd919cec1c2705
archive=0b3335fb8458e0ebcddc327075a49b9de87ea8c5a6dd91a2e48016ae0662ba23
for change in "s/$source_id/$archive/" "s/$archive/$source_id/" 's@archive/4@archive/04@' \
    's/v155/v154/' 's/v155/v0155/' 's/ 97$/ 96/' 's/ 97$/ 097/' 's/ 97$/ 0/' \
    's/ 97$/ 18446744073709551616/' 's/ 97$/ 97 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    check 1 source-archive-v4 "$src" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
check 1 source-archive-v4 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/edit"
edit() {
    file=src/ed25519$2.mkt
    sed "$3" "$src/$file" >"$tmp/edit/$file"
    check 1 source-archive-v4 "$tmp/edit" "$pin"
    sed -n "s/^$1 //p" "$pins/ed25519-control-pins" >"$tmp/rebound"
    check "$4" source-archive-v4 "$tmp/edit" "$tmp/rebound"
    if [ "$4" = 3 ]; then
        grep -Fq "open ed25519::$5" "$tmp/out"
    fi
    cp "$src/$file" "$tmp/edit/$file"
}
edit join '' 's/bytes\[32 + i\] = signature\.s\[i\];/bytes[32 + i] = signature.r[i];/' 3 to_bytes
edit split '' 's/s\[i\] = bytes\[32 + i\];/s[i] = bytes[i];/' 3 split
edit test '' 's/bytes\[32\] = 3;/bytes[32] = 4;/' 3 preserves_component_order_and_bits
edit wrong .spec 's/from_slice(WIRE) == Some(SIGNATURE);/from_slice(WIRE) == Some(REVERSED);/' 3 @example5
edit length '' 's/if bytes.len() != 64 {/if bytes.len() < 64 {/' 3 from_slice
edit variant .spec 's/from_slice(\[128u8; 65\])/from_slice([128u8; 72])/' 0 ''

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

structure m_codec.T_Packet where
  f_left : List Int
  f_right : List Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Packet :=
  ⟨({ f_left := ([] : List Int), f_right := ([] : List Int) } : MakotoPkg.m_codec.T_Packet)⟩

end
end MakotoPkg
'
claim='((3 : Int) = (3 : Int)) ∧ (∀ w0 : MakotoPkg.m_codec.T_Packet, ((some ({ f_left := ([(12 : Int), (128 : Int)] : List Int), f_right := (List.replicate (3 : Nat) (255 : Int)) } : MakotoPkg.m_codec.T_Packet)) = (some w0)) → ((((Makoto.Seq.len w0.f_left) = (2 : Int)) ∧ (∀ w1 : Int, ((0 : Int) ≤ w1) → ((w1 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get w0.f_left w1)) ∧ ((Makoto.Seq.get w0.f_left w1) ≤ (255 : Int)))))) ∧ (((Makoto.Seq.len w0.f_right) = (3 : Int)) ∧ (∀ w1 : Int, ((0 : Int) ≤ w1) → ((w1 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get w0.f_right w1)) ∧ ((Makoto.Seq.get w0.f_right w1) ≤ (255 : Int))))))))'
sample() {
    printf '%s\000sample::payload#s1.assert.1\000%s\000' "$2" "$3" >"$tmp/sample"
    check "$1" archive-coverage-v155 "$tmp/sample" "$(digest "$tmp/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* some_arrays 1 open 0$' "$tmp/out"; fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v154 "$tmp/sample" "$(digest "$tmp/sample")"
for change in 's/(3 : Int) = (3 : Int)/(3 : Int) = (4 : Int)/' \
    's/(128 : Int)/(256 : Int)/' 's/(12 : Int)/(-1 : Int)/' 's/(128 : Int)/(18446744073709551616 : Int)/' \
    's/(3 : Nat)/(2 : Nat)/' 's/(3 : Nat)/(18446744073709551616 : Nat)/' \
    's/= (2 : Int)/= (3 : Int)/' 's/w1 < (3 : Int)/w1 < (4 : Int)/' \
    's/get w0\.f_right w1/get w0.f_left w1/g' 's/∀ w1/∀ w0/g' \
    's/∀ w0/∀ w2/' 's/= (some w0)/= (some w1)/' \
    's/\.T_Packet/.T_Unknown/' 's/f_right :=/f_left :=/' 's/→/∧/' 's/)$//'; do
    changed=$(printf '%s\n' "$claim" | sed "$change")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for change in 's/f_right : List Int/f_right : Int/' 's/f_left : List Int/f_right : List Int/' \
    's/structure m_codec/structure m_other/'; do
    changed=$(printf '%s' "$defs" | sed "$change")
    sample 3 "$changed
" "$claim"
done
echo 'Verified 97 serialization statements, a second valid source and rejection of 5 repinned false sources.'
