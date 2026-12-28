#!/bin/sh
# Check closed parser contracts and their precise model dependencies.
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
    "$derive" archive-coverage-v86 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* spelling 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_word.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_word.sf_scan (x0_d : List Int) (x0_i : Int) (x0_j : Int) (x0_k : Int) : Prop :=
  False

def m_word.sf_second_ok (x0_a : Int) (x0_b : Int) : Prop :=
  False

def m_word.sf_trailing (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_word.sf_walk (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_at = x0_end then True else (let b4_lead : Int := Makoto.Seq.get x0_data x0_at; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_word.sf_walk x0_data (x0_at + (1 : Int)) x0_end) else (if c3 : (x0_end - x0_at) ≥ (16 : Int) then (MakotoPkg.m_word.sf_scan x0_data x0_at x0_end (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_word.sf_trailing (Makoto.Seq.get x0_data x0_at)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_at + (1 : Int)) + (MakotoPkg.m_word.sf_trailing b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_end then (MakotoPkg.m_word.sf_second_ok b4_lead (Makoto.Seq.get x0_data (x0_at + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_at + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_data b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_word.sf_walk x0_data b5_stop x0_end) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_end - x0_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_word.sf_accepts (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_word.sf_walk x0_data x0_at x0_end)

def m_word.sf_bits (x0_initial : Int) (x0_count : Int) : Int :=
  if g0 : (((0 : Int) ≤ x0_initial) ∧ (x0_initial ≤ (65535 : Int))) ∧ ((0 : Int) ≤ x0_count) then (if c1 : x0_count = (0 : Int) then x0_initial else (let b0_previous : Int := MakotoPkg.m_word.sf_bits x0_initial (x0_count - (1 : Int)); let b1_shifted : Int := (b0_previous * (2 : Int)) % (65536 : Int); if c2 : (Makoto.band (16 : Nat) false b0_previous (32768 : Int)) ≠ (0 : Int) then (Makoto.bxor (16 : Nat) false b1_shifted (4129 : Int)) else b1_shifted)) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_word.sf_crc (x0_data : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (let b0_last : Int := (Makoto.Seq.len x0_data) - (1 : Int); MakotoPkg.m_word.sf_bits (Makoto.bxor (16 : Nat) false (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_data (0 : Int) b0_last)) ((Makoto.Seq.get x0_data b0_last) * (256 : Int))) (8 : Int))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_data) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_word.sf_hex_digit (x0_value : Int) (x0_index : Int) : Int :=
  if (Makoto.band (16 : Nat) false (x0_value / (Makoto.pow2 (((3 : Int) - x0_index) * (4 : Int)))) (15 : Int)) < (10 : Int) then ((48 : Int) + (Makoto.band (16 : Nat) false (x0_value / (Makoto.pow2 (((3 : Int) - x0_index) * (4 : Int)))) (15 : Int))) else ((55 : Int) + (Makoto.band (16 : Nat) false (x0_value / (Makoto.pow2 (((3 : Int) - x0_index) * (4 : Int)))) (15 : Int)))

def m_word.sf_valid (x0_tag : List Int) (x0_candidate : List Int) : Prop :=
  (((((((Makoto.Seq.len x0_tag) + (1 : Int)) < ((Makoto.Seq.len x0_candidate) - (5 : Int))) ∧ ((Makoto.Seq.get x0_candidate (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.get x0_candidate ((Makoto.Seq.len x0_candidate) - (5 : Int))) = (35 : Int))) ∧ ((Makoto.Seq.subrange x0_candidate (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ (MakotoPkg.m_word.sf_accepts x0_candidate (0 : Int) ((Makoto.Seq.len x0_candidate) - (5 : Int)))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_candidate ((((Makoto.Seq.len x0_candidate) - (5 : Int)) + (1 : Int)) + b1_i)) = (MakotoPkg.m_word.sf_hex_digit (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_candidate (0 : Int) ((Makoto.Seq.len x0_candidate) - (5 : Int)))) b1_i)))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_word
ty="$mod.T_Region"
vars="∀ (x0_tag : List Int) (x0_data : List Int) (x0_aux : List Int) (x0_out : Option $ty) (x0_saved : Option $ty),"
contract="  (h3 : match x0_out with | some b0_r => (((($mod.sf_valid x0_tag x0_data) ∧ (b0_r.f_start = ((Makoto.Seq.len x0_tag) + (1 : Int)))) ∧ (b0_r.f_start < b0_r.f_end)) ∧ ((b0_r.f_end + (5 : Int)) = (Makoto.Seq.len x0_data))) | none => (¬($mod.sf_valid x0_tag x0_data))) →
  (h4 : x0_saved = x0_out) →"
good='([(90 : Int), (58 : Int), (55 : Int), (35 : Int), (70 : Int), (57 : Int), (55 : Int), (57 : Int)] : List Int)'
bad='([(90 : Int), (58 : Int), (255 : Int), (35 : Int), (65 : Int), (49 : Int), (51 : Int), (68 : Int)] : List Int)'
empty='([(90 : Int), (58 : Int), (35 : Int), (54 : Int), (66 : Int), (54 : Int), (50 : Int)] : List Int)'
unknown='([(90 : Int), (58 : Int), (195 : Int), (169 : Int), (35 : Int), (70 : Int), (67 : Int), (70 : Int), (48 : Int)] : List Int)'
some="x0_saved = (some ({ f_start := (2 : Int), f_end := (3 : Int) } : $ty))"
none="x0_saved = (none : Option $ty)"
prefix="$vars
  (h1 : x0_tag = ([(90 : Int)] : List Int)) →"
yes="$prefix
  (h2 : x0_data = $good) →
$contract
  $some"
no="$prefix
  (h2 : x0_data = $bad) →
$contract
  $none"
ambiguous="$prefix
  (h2 : x0_data = $unknown) →
$contract"
claim 0 valid "$yes"
claim 0 invalid "$no"
claim 0 empty_body "$prefix
  (h2 : (x0_aux = x0_tag) ∧ (x0_data = $empty)) →
$contract
  $none"
claim 0 conjunction "$prefix
  (h2 : (x0_aux = x0_tag) ∧ (x0_data = $good)) →
$contract
  ($some) ∧ ($some)"
claim 3 disjunction "$prefix
  (h2 : (x0_aux = x0_tag) ∨ (x0_data = $good)) →
$contract
  $some"
claim 3 branch "$prefix
  (h2 : (x0_aux = x0_tag) → (x0_data = $good)) →
$contract
  $some"
claim 3 reversed "$prefix
  (h2 : x0_data = $good) →
$contract
  $none"
claim 3 mixed "$prefix
  (h2 : x0_data = $good) →
$contract
  ($some) ∧ ($none)"
claim 3 unhandled_some "$ambiguous
  x0_saved = (some ({ f_start := (2 : Int), f_end := (4 : Int) } : $ty))"
claim 3 unhandled_none "$ambiguous
  $none"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate lowercase '/(h2 /s/70 :/102 :/' "$yes"
mutate other_tag '/(h1 /s/90 :/91 :/' "$yes"
mutate body '/(h2 /s/55 :/56 :/' "$yes"
mutate punctuation '/(h2 /s/58 :/59 :/' "$yes"
mutate checksum '/(h2 /s/57 :/56 :/' "$yes"
mutate length '/(h2 /s/35 : Int), /35 : Int), (0 : Int), /' "$yes"
mutate alias '/(h4 /d' "$yes"
mutate early '/(h3 /s/x0_data/x0_aux/' "$yes"
mutate capture 's/b0_r/x0_saved/g' "$yes"
mutate start 's/f_start := (2/f_start := (1/' "$yes"
mutate end 's/f_end := (3/f_end := (4/' "$yes"
mutate needle '/(h2 /s/90 :/300 :/' "$yes"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model wrong_add 's/(55 : Int)/(87 : Int)/' "$yes"
bad_model wrong_count '/b0_last/s/(8 : Int)/(7 : Int)/' "$yes"
bad_model wrong_step 's/4129/4130/' "$yes"
bad_model wrong_base 's/(65535 : Int)/(0 : Int)/' "$yes"
bad_model wrong_walk 's/244 : Int/255 : Int/' "$no"
bad_model wrong_span 's/f_end : Int/f_count : Int/' "$yes"
bad_model wrong_formula 's/58 : Int/59 : Int/' "$yes"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Literal spelling controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 2466f5939edbe9490176e7ba6b2dd26594ab772da3259e7c19ac1fa0b46cb930 ]
    grep -q '^total 2804 .* spelling 3 open 140$' "$tmp/out"
    echo 'Matched the ordered list of 140 open Norito statements.'
fi
