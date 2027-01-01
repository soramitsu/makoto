#!/bin/sh
# Check guarded recurrences against complete declarations and bounded ranges.
set -eu
export LC_ALL=C
derive=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
pin() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$1")
    else
        hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
run() {
    code=0
    "$derive" archive-coverage-v9 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_power (x2_radix : Int) (x2_n : Int) : Int :=
  if g0 : (x2_radix > (0 : Int)) ∧ (x2_n ≥ (0 : Int)) then (if c1 : x2_n = (0 : Int) then (1 : Int) else (x2_radix * (MakotoPkg.m_sample.sf_power x2_radix (x2_n - (1 : Int))))) else (0 : Int)
termination_by (x2_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_read (x2_data : List Int) (x2_at : Int) (x2_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_data)) → (((0 : Int) ≤ (Makoto.Seq.get x2_data w0)) ∧ ((Makoto.Seq.get x2_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x2_at) ∧ ((0 : Int) ≤ x2_width)) ∧ ((x2_at + x2_width) ≤ (Makoto.Seq.len x2_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x2_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x2_data x2_at) + ((256 : Int) * (MakotoPkg.m_sample.sf_read x2_data (x2_at + (1 : Int)) (x2_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x2_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#d.example.2\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.example.2' "$tmp/out"
    else
        grep -q '^total 1 .* radix 1 open 0$' "$tmp/out"
    fi
}
base=$defs
power='MakotoPkg.m_sample.sf_power'
read_word='MakotoPkg.m_sample.sf_read'
power_test() {
    claim "$1" "$2" "($power ($3 : Int) ($4 : Int)) = ($5 : Int)"
}
power_test 0 cubed 5 3 125
power_test 3 smaller 5 3 124
power_test 3 larger 5 3 126
power_test 0 zero-exponent 255 0 1
power_test 3 zero-radix 0 0 1
power_test 3 negative-exponent 2 -1 2
power_test 3 negative-base -1 2 1
power_test 3 excessive-depth 1 65 1
power_test 3 overflow 3 41 18026252303461234787
power_test 3 carry 2 64 0
claim 0 exact-modulus "∀ (x0_n : Int),
  (h1 : x0_n ≤ (18446744073709551615 : Int)) →
  x0_n < ($power (256 : Int) (8 : Int))"
claim 3 crossed-modulus "∀ (x0_n : Int),
  (h1 : x0_n ≤ (18446744073709551615 : Int)) →
  x0_n < ($power (256 : Int) (7 : Int))"
bytes='([(13 : Int), (52 : Int), (18 : Int)] : List Int)'
word_test() {
    claim "$1" "$2" "($read_word $bytes ($3 : Int) ($4 : Int)) = ($5 : Int)"
}
word_test 0 low-first 1 2 4660
word_test 3 big-endian 1 2 13330
word_test 3 wrong-offset 0 2 4660
word_test 3 past-end 2 2 18
word_test 3 negative-offset -1 2 4660
word_test 3 negative-width 0 -1 0
word_test 0 empty-at-end 3 0 0
word_test 3 invalid-empty 4 0 0
bytes='([(256 : Int), (52 : Int), (18 : Int)] : List Int)'
word_test 3 invalid-outside 1 2 4660
bytes='([(52 : Int), (-1 : Int)] : List Int)'
word_test 3 negative-digit 0 1 52
bytes='([(255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int)] : List Int)'
word_test 0 full-word 0 8 18446744073709551615
word_test 3 underflow 0 8 18446744073709551614
bytes='([(13 : Int), (52 : Int), (18 : Int)] : List Int)'
range_test() {
    claim "$1" "$2" "(($power (5 : Int) (3 : Int)) = (125 : Int)) ∧ ($3)"
}
range_test 0 half-open '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → (i0 < (5 : Int))'
range_test 3 upper-false '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → (i0 < (4 : Int))'
range_test 3 lower-false '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → ((2 : Int) < i0)'
range_test 3 binder-mismatch '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i1 < (5 : Int))) → True'
range_test 3 nested '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → (∀ i0 : Int, False)'
range_test 3 too-wide '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (131 : Int))) → True'
range_test 0 empty '∀ i0 : Int, (((5 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → False'
range_test 0 reversed '∀ i0 : Int, (((6 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → False'
range_test 0 witness '∃ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) ∧ (i0 = (4 : Int))'
range_test 3 no-witness '∃ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) ∧ (i0 = (5 : Int))'
range_test 3 empty-witness '∃ i0 : Int, (((5 : Int) ≤ i0) ∧ (i0 < (5 : Int))) ∧ True'
range_test 3 wrong-connective '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) ∧ True'
range_test 3 unknown '∀ i0 : Int, (((2 : Int) ≤ i0) ∧ (i0 < (5 : Int))) → (MakotoPkg.m_sample.sf_other i0)'
# Re-pin each mutated declaration set to test the equation check.
change() {
    defs=$(printf '%s' "$base" | sed "$1")
    defs="$defs
"
    [ "$base" != "$defs" ]
}
change 's/x2_radix > /x2_radix ≥ /'
power_test 3 guard 5 3 125
change 's/x2_radix \* /x2_radix + /'
power_test 3 arithmetic 5 3 125
change 's/x2_n - (1 : Int)/x2_n - (2 : Int)/'
power_test 3 step 5 3 125
change 's/MakotoPkg.m_sample.sf_power/MakotoPkg.m_sample.sf_read/'
power_test 3 callee 5 3 125
change 's/else (0 : Int)/else (1 : Int)/'
power_test 3 fallback 5 3 125
change 's/termination_by (x2_n + (1/termination_by (x2_n + (2/'
power_test 3 measure 5 3 125
change 's/(256 : Int)/(257 : Int)/'
word_test 3 radix 1 2 4660
change 's/x2_at + (1 : Int)/x2_at + (0 : Int)/'
word_test 3 stalled 1 2 4660
change 's/x2_width - (1 : Int)/x2_width - (2 : Int)/'
word_test 3 leap 1 2 4660
change 's/≤ (255 : Int)/≤ (127 : Int)/'
word_test 3 byte-domain 1 2 4660
change 's/namespace MakotoPkg/namespace Other/'
word_test 3 namespace 1 2 4660
defs="$base$base"
word_test 3 duplicate 1 2 4660
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Radix controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5ee73fa062119140f2f0bed6edf3777ca34b11b0671561daa5601c40c3e3c6b6 ]
    grep -q '^total 2804 .* open 622$' "$tmp/out"
    echo 'Matched the ordered list of 622 open Norito statements.'
fi
