#!/bin/sh
# Check closed byte output, preservation and formatting refusal.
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
    "$derive" archive-coverage-v87 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* formatted 1 open 0$' "$tmp/out"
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

def m_word.sf_can_format (x0_cap : Int) (x0_tag : List Int) (x0_body : List Int) : Prop :=
  (((((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)) ≤ x0_cap) ∧ (MakotoPkg.m_word.sf_accepts x0_tag (0 : Int) (Makoto.Seq.len x0_tag))) ∧ (MakotoPkg.m_word.sf_accepts x0_body (0 : Int) (Makoto.Seq.len x0_body))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_word
vars='∀ (x0_tag : List Int) (x0_body : List Int) (x0_old : List Int) (x0_new : List Int) (x0_copy : List Int) (x0_out : Option Int) (x0_saved : Option Int),'
prefix="$vars
  (h1 : x0_tag = ([(90 : Int)] : List Int)) →
  (h2 : x0_body = ([(55 : Int)] : List Int)) →"
contract="  (h4 : (Makoto.Seq.len x0_new) = (Makoto.Seq.len x0_old)) →
  (h5 : match x0_out with | some b0_n => ((((((((($mod.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body) ∧ (b0_n = (((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)))) ∧ (b0_n ≤ (Makoto.Seq.len x0_new))) ∧ ((Makoto.Seq.subrange x0_new (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ ((Makoto.Seq.get x0_new (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.subrange x0_new ((Makoto.Seq.len x0_tag) + (1 : Int)) (b0_n - (5 : Int))) = x0_body)) ∧ ((Makoto.Seq.get x0_new (b0_n - (5 : Int))) = (35 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_new ((b0_n - (4 : Int)) + b1_i)) = ($mod.sf_hex_digit ($mod.sf_crc (Makoto.Seq.subrange x0_new (0 : Int) (b0_n - (5 : Int)))) b1_i)))) ∧ ((Makoto.Seq.subrange x0_new b0_n (Makoto.Seq.len x0_new)) = (Makoto.Seq.subrange x0_old b0_n (Makoto.Seq.len x0_new)))) | none => ((x0_new = x0_old) ∧ (¬($mod.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body)))) →
  (h6 : x0_saved = x0_out) →
  (h7 : x0_copy = x0_new) →"
good='([(90 : Int), (58 : Int), (55 : Int), (35 : Int), (70 : Int), (57 : Int), (55 : Int), (57 : Int), (99 : Int)] : List Int)'
room='(List.replicate (9 : Nat) (99 : Int))'
short='(List.replicate (7 : Nat) (99 : Int))'
none='x0_saved = (none : Option Int)'
some='x0_saved = (some (8 : Int))'
yes="$prefix
  (h3 : x0_old = $room) →
$contract
  ($some) ∧ (x0_copy = $good)"
no="$prefix
  (h3 : x0_old = $short) →
$contract
  ($none) ∧ (x0_copy = $short)"
bad="$vars
  (h1 : x0_tag = ([(90 : Int)] : List Int)) →
  (h2 : x0_body = ([(255 : Int)] : List Int)) →
  (h3 : x0_old = $room) →
$contract
  ($none) ∧ (x0_copy = $room)"
claim 0 preserved_tail "$yes"
claim 0 short "$no"
claim 0 invalid "$bad"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate old_tail '/(h3 /s/99 :/98 :/' "$yes"
mutate new_tail '/∧ (x0_copy /s/99 :/98 :/' "$yes"
mutate body '/(h2 /s/55 :/54 :/' "$yes"
mutate no_size '/(h4 /d' "$yes"
mutate isolated '/(h7 /d' "$yes"
mutate unsupported '/(h2 /s/255 :/195 :/' "$bad"
mutate ample '/(h3 /s/(7 :/(9 :/' "$no"
mutate admissible '/(h2 /s/255 :/32 :/' "$bad"
mutate changed_checksum '/∧ (x0_copy /s/70 :/71 :/' "$yes"
mutate returned '/∧ (x0_copy /s/8 :/9 :/' "$yes"
mutate result '/∧ (x0_copy /s/(none : Option Int)/(some (1 : Int))/' "$bad"
mutate altered '/∧ (x0_copy /s/99 :/98 :/' "$no"
mutate other_digit '/(h5 /s/sf_hex_digit/sf_other/' "$yes"
mutate capture '/(h5 /s/b1_i/b0_n/g' "$yes"
mutate excess '/(h5 /s/(4 :/(5 :/' "$yes"
mutate lost_input '/(h5 /s/x0_old/x0_new/g' "$no"
mutate no_prefix '/(h5 /s/b0_n - (5/b0_n - (6/' "$yes"
mutate unbound '/(h6 /d' "$no"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model bound '/x0_cap) ∧/s/6 : Int/5 : Int/' "$no"
bad_model shadow 's/x0_body/x0_tag/g' "$bad"
bad_model wrong_add 's/(55 : Int)/(87 : Int)/' "$yes"
bad_model different_lead 's/244 : Int/255 : Int/' "$bad"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Literal formatting controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fae55ba47fdbd00adcfc6813bb6bf33dbb28744d145febaa2a662c2e84fb2df3 ]
    grep -q '^total 2804 .* formatted 3 open 137$' "$tmp/out"
    echo 'Matched the ordered list of 137 open Norito statements.'
fi
