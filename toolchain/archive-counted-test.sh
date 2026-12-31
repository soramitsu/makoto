#!/bin/sh
# Check initial, final and nested steps of a checked prefix fold.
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
    "$derive" archive-coverage-v84 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* counted 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_part.sf_step (x0_initial : Int) (x0_count : Int) : Int :=
  if g0 : (((0 : Int) ≤ x0_initial) ∧ (x0_initial ≤ (65535 : Int))) ∧ ((0 : Int) ≤ x0_count) then (if c1 : x0_count = (0 : Int) then x0_initial else (let b0_previous : Int := MakotoPkg.m_part.sf_step x0_initial (x0_count - (1 : Int)); let b1_shifted : Int := (b0_previous * (2 : Int)) % (65536 : Int); if c2 : (Makoto.band (16 : Nat) false b0_previous (32768 : Int)) ≠ (0 : Int) then (Makoto.bxor (16 : Nat) false b1_shifted (4129 : Int)) else b1_shifted)) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_part.sf_value (x0_data : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (let b0_last : Int := (Makoto.Seq.len x0_data) - (1 : Int); MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) b0_last)) ((Makoto.Seq.get x0_data b0_last) * (256 : Int))) (8 : Int))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_data) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
mod='MakotoPkg.m_part'
list="(Makoto.Seq.subrange x0_data (0 : Int) x0_i)"
prefix="($mod.sf_value $list)"
input="(Makoto.bxor (16 : Nat) false $prefix ((Makoto.Seq.get x0_data x0_i) * (256 : Int)))"
inner="($mod.sf_step $input x0_steps)"
goal="x0_after = ($mod.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_end))"
vars='∀ (x0_data : List Int) (x0_end : Int) (x0_i : Int) (x0_steps : Int) (x0_next : Int) (x0_before : Int) (x0_after : Int) (x0_acc : Int) (x0_mask : Int) (x0_test : Bool) (x0_shift : Int) (x0_t : Int) (x0_u : Int) (x0_v : Int) (x0_byte : Int),'
domain='  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →'
extent='  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_data))) →'
prior="  (h3 : x0_before = $prefix) →
  (h4 : ((0 : Int) ≤ x0_before) ∧ (x0_before ≤ (65535 : Int))) →"
empty="$vars
$domain
  (h2 : x0_end = (0 : Int)) →
  (h3 : x0_after = (65535 : Int)) →
  $goal"
full="$vars
$domain
$extent
  (h3 : x0_after = $inner) →
  (h4 : x0_steps = (8 : Int)) →
  (h5 : x0_end = (x0_i + (1 : Int))) →
  $goal"
init="$vars
$domain
$extent
$prior
  (h5 : x0_steps = (0 : Int)) →
  (h6 : x0_byte = (Makoto.Seq.get x0_data x0_i)) →
  (h7 : x0_t = (x0_byte * (256 : Int))) →
  (h8 : x0_after = (Makoto.bxor (16 : Nat) false x0_before x0_t)) →
  x0_after = $inner"
next="$vars
$domain
$extent
$prior
  (h5 : x0_acc = $inner) →
  (h6 : (0 : Int) ≤ x0_steps) →
  (h7 : x0_next = (x0_steps + (1 : Int))) →
  (h8 : x0_mask = (Makoto.band (16 : Nat) false x0_acc (32768 : Int))) →
  (h9 : x0_test = (decide (x0_mask ≠ (0 : Int)))) →
  (h10 : x0_shift = ((x0_acc * (2 : Int)) % (65536 : Int))) →
  (h11 : (x0_test = true) → (x0_t = x0_shift)) →
  (h12 : (x0_test = true) → (x0_u = (Makoto.bxor (16 : Nat) false x0_t (4129 : Int)))) →
  (h13 : (x0_test = true) → (x0_v = x0_u)) →
  (h14 : (x0_test = true) → (x0_after = x0_v)) →
  (h15 : (x0_test = false) → (x0_after = x0_shift)) →
  x0_after = ($mod.sf_step $input x0_next)"
claim 0 empty "$empty"
claim 0 full "$full"
claim 0 init "$init"
claim 0 update "$next"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
reject not_zero "$empty" '/(h2 :/s/(0 : Int)/(1 : Int)/'
reject bad_initial "$empty" '/(h3 :/s/65535/65534/'
reject missing_domain "$full" '/(h1 :/d'
reject index_end "$full" '/(h2 :/s/</≤/'
reject wrong_alias "$full" '/(h3 :/s/x0_i/x0_end/g'
reject seven_steps "$full" '/(h4 :/s/(8 : Int)/(7 : Int)/'
reject no_progress "$full" '/(h5 :/s/(1 : Int)/(0 : Int)/'
reject no_bound "$init" '/(h4 :/d'
reject wrong_count "$init" '/(h5 :/s/(0 : Int)/(1 : Int)/'
reject wrong_byte "$init" '/(h6 :/s/x0_i/x0_end/'
reject different_shift "$init" '/(h7 :/s/256/255/'
reject swapped_input "$init" '/(h8 :/s/x0_before/x0_acc/'
reject prior_domain "$next" '/(h4 :/s/65535/65536/'
reject wrong_prefix "$next" '/(h5 :/s/x0_i/x0_end/g'
reject negative_steps "$next" '/(h6 :/d'
reject skipped_step "$next" '/(h7 :/s/(1 : Int)/(2 : Int)/'
reject different_mask "$next" '/(h8 :/s/32768/32767/'
reject inverted "$next" '/(h9 :/s/≠/=/'
reject different_modulus "$next" '/(h10 :/s/65536/65535/'
reject wrong_branch "$next" '/(h11 :/s/true/false/'
reject different_constant "$next" '/(h12 :/s/4129/4130/'
reject missing_alias "$next" '/(h13 :/d'
reject missing_true "$next" '/(h14 :/d'
reject missing_false "$next" '/(h15 :/d'
bad_model() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model wrong_base '/@dite/s/65535/0/' "$empty"
bad_model wrong_step '/@dite/s/(8 : Int)/(9 : Int)/' "$full"
bad_model different_last '/@dite/s/ - (1 : Int)/ - (2 : Int)/' "$full"
bad_model changed_guard 's/255 : Int/254 : Int/' "$full"
bad_model wrong_update 's/4129/4130/' "$next"
bad_model initial_range 's/65535/65534/' "$init"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Counted prefix controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = ad6bb2359210e5d603adb3ec1709309592d4134ed2b095e7a41aa633b7bd8df9 ]
    grep -q '^total 2804 .* counted 4 open 147$' "$tmp/out"
    echo 'Matched the ordered list of 147 open Norito statements.'
fi
