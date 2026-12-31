#!/bin/sh
# Check filtering of a nonzero word and rejection of invalid Unicode scalars.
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
    "$derive" archive-coverage-v124 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* filtered 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_coder.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_coder.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_coder.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
scalar="∀ (x0_data : List Int) (x0_start : Int) (x0_limit : Int) (x0_raw : Option MakotoPkg.m_coder.T_Number) (x0_read : Option MakotoPkg.m_coder.T_Number) (x0_item : MakotoPkg.m_coder.T_Number) (x0_value : Int) (x0_check : Bool) (x0_accepted : Bool) (x0_first : Option MakotoPkg.m_coder.T_Number) (x0_second : Option MakotoPkg.m_coder.T_Number) (x0_chosen : Option MakotoPkg.m_coder.T_Number) (x0_present : Option MakotoPkg.m_coder.T_Number) (x0_absent : Option MakotoPkg.m_coder.T_Number) (x0_answer : Option MakotoPkg.m_coder.T_Number),
  (h5 : match x0_raw with | some b0_num => (((((((x0_start ≤ b0_num.f_next) ∧ (b0_num.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_word_width (4 : Int))) ∧ (b0_num.f_next = (x0_start + (4 : Int)))) ∧ (b0_num.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int)))) ∧ (b0_num.f_value < (MakotoPkg.m_coder.sf_capacity (256 : Int) (4 : Int)))) | none => (((¬(MakotoPkg.m_coder.sf_word_width (4 : Int))) ∨ (x0_limit > (Makoto.Seq.len x0_data))) ∨ ((x0_start + (4 : Int)) > x0_limit))) →
  (h6 : x0_read = x0_raw) →
  (h8 : ((Option.isSome x0_read) = true) → (x0_read = (some x0_item))) →
  (h9 : ((Option.isSome x0_read) = true) → ((((0 : Int) ≤ x0_item.f_value) ∧ (x0_item.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_item.f_next) ∧ (x0_item.f_next ≤ (18446744073709551615 : Int))))) →
  (h10 : ((Option.isSome x0_read) = true) → (x0_value = x0_item.f_value)) →
  (h12 : ((Option.isSome x0_read) = true) → ((x0_check = true) ↔ ((x0_value ≤ (1114111 : Int)) ∧ ((x0_value < (55296 : Int)) ∨ (x0_value > (57343 : Int)))))) →
  (h13 : ((Option.isSome x0_read) = true) → (x0_accepted = x0_check)) →
  (h15 : ((Option.isSome x0_read) = true) → ((x0_accepted = true) → (x0_first = (some x0_item)))) →
  (h17 : ((Option.isSome x0_read) = true) → ((x0_accepted = false) → (x0_second = (none : Option MakotoPkg.m_coder.T_Number)))) →
  (h19 : ((Option.isSome x0_read) = true) → ((x0_accepted = true) → (x0_chosen = x0_first))) →
  (h20 : ((Option.isSome x0_read) = true) → ((x0_accepted = false) → (x0_chosen = x0_second))) →
  (h21 : ((Option.isSome x0_read) = true) → (x0_present = x0_chosen)) →
  (h23 : ((Option.isSome x0_read) = false) → (x0_absent = (none : Option MakotoPkg.m_coder.T_Number))) →
  (h25 : ((Option.isSome x0_read) = true) → (x0_answer = x0_present)) →
  (h26 : ((Option.isSome x0_read) = false) → (x0_answer = x0_absent)) →
  match x0_answer with | some b0_num => (((((((x0_start ≤ b0_num.f_next) ∧ (b0_num.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (b0_num.f_next = (x0_start + (4 : Int)))) ∧ (b0_num.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int)))) ∧ (b0_num.f_value ≤ (1114111 : Int))) ∧ ((b0_num.f_value < (55296 : Int)) ∨ (b0_num.f_value > (57343 : Int)))) | none => ((((x0_limit > (Makoto.Seq.len x0_data)) ∨ ((x0_start + (4 : Int)) > x0_limit)) ∨ ((MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int)) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int)) ≤ (57343 : Int))))"
positive="∀ (x0_data : List Int) (x0_start : Int) (x0_limit : Int) (x0_width : Int) (x0_check : Bool) (x0_raw : Option MakotoPkg.m_coder.T_Number) (x0_read : Option MakotoPkg.m_coder.T_Number) (x0_item : MakotoPkg.m_coder.T_Number) (x0_value : Int) (x0_zeroed : Bool) (x0_first : Option MakotoPkg.m_coder.T_Number) (x0_second : Option MakotoPkg.m_coder.T_Number) (x0_chosen : Option MakotoPkg.m_coder.T_Number) (x0_present : Option MakotoPkg.m_coder.T_Number) (x0_absent : Option MakotoPkg.m_coder.T_Number) (x0_answer : Option MakotoPkg.m_coder.T_Number),
  (h5 : x0_check = (decide (x0_width = (1 : Int)))) →
  (h6 : x0_check = false) →
  (h8 : match x0_raw with | some b0_num => (((((((x0_start ≤ b0_num.f_next) ∧ (b0_num.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_word_width x0_width)) ∧ (b0_num.f_next = (x0_start + x0_width))) ∧ (b0_num.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start x0_width))) ∧ (b0_num.f_value < (MakotoPkg.m_coder.sf_capacity (256 : Int) x0_width))) | none => (((¬(MakotoPkg.m_coder.sf_word_width x0_width)) ∨ (x0_limit > (Makoto.Seq.len x0_data))) ∨ ((x0_start + x0_width) > x0_limit))) →
  (h9 : x0_read = x0_raw) →
  (h11 : ((Option.isSome x0_read) = true) → (x0_read = (some x0_item))) →
  (h12 : ((Option.isSome x0_read) = true) → ((((0 : Int) ≤ x0_item.f_value) ∧ (x0_item.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_item.f_next) ∧ (x0_item.f_next ≤ (18446744073709551615 : Int))))) →
  (h13 : ((Option.isSome x0_read) = true) → (x0_value = x0_item.f_value)) →
  (h15 : ((Option.isSome x0_read) = true) → (x0_zeroed = (decide (x0_value = (0 : Int))))) →
  (h17 : ((Option.isSome x0_read) = true) → ((x0_zeroed = true) → (x0_first = (none : Option MakotoPkg.m_coder.T_Number)))) →
  (h19 : ((Option.isSome x0_read) = true) → ((x0_zeroed = false) → (x0_second = (some x0_item)))) →
  (h21 : ((Option.isSome x0_read) = true) → ((x0_zeroed = true) → (x0_chosen = x0_first))) →
  (h22 : ((Option.isSome x0_read) = true) → ((x0_zeroed = false) → (x0_chosen = x0_second))) →
  (h23 : ((Option.isSome x0_read) = true) → (x0_present = x0_chosen)) →
  (h25 : ((Option.isSome x0_read) = false) → (x0_absent = (none : Option MakotoPkg.m_coder.T_Number))) →
  (h27 : ((Option.isSome x0_read) = true) → (x0_answer = x0_present)) →
  (h28 : ((Option.isSome x0_read) = false) → (x0_answer = x0_absent)) →
  match x0_answer with | some b0_num => (((((((x0_start ≤ b0_num.f_next) ∧ ((b0_num.f_next ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_coder.sf_word_width x0_width)) ∧ (x0_width > (1 : Int))) ∧ (b0_num.f_next = (x0_start + x0_width))) ∧ (b0_num.f_value > (0 : Int))) ∧ (b0_num.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start x0_width))) | none => (((((¬(MakotoPkg.m_coder.sf_word_width x0_width)) ∨ (x0_width = (1 : Int))) ∨ (x0_limit > (Makoto.Seq.len x0_data))) ∨ ((x0_start + x0_width) > x0_limit)) ∨ ((MakotoPkg.m_coder.sf_le_value x0_data x0_start x0_width) = (0 : Int)))"
claim 0 scalar "$scalar"
claim 0 positive "$positive"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate larger '/(h12 /s/1114111/1114112/' "$scalar"
mutate lower_edge '/(h12 /s/ < / ≤ /' "$scalar"
mutate upper_edge '/(h12 /s/ > / ≥ /' "$scalar"
mutate inverted '/(h12 /s/↔/→/' "$scalar"
mutate projection '/(h10 /s/f_value/f_next/' "$scalar"
mutate rejected '/(h17 /s/false/true/' "$scalar"
mutate wrong_join '/(h19 /s/x0_first/x0_second/' "$scalar"
mutate missing_join '/(h20 /d' "$scalar"
mutate absent '/(h23 /d' "$scalar"
mutate changed_range '/^  match /s/55296/55297/g' "$scalar"
mutate zero '/(h15 /s/0 : Int/1 : Int/' "$positive"
mutate width '/(h5 /s/1 : Int/2 : Int/' "$positive"
mutate no_guard '/(h6 /d' "$positive"
mutate no_domain '/(h12 /d' "$positive"
mutate missing_filter '/(h17 /d' "$positive"
mutate unchanged '/(h19 /s/false/true/' "$positive"
mutate swapped '/(h22 /s/x0_second/x0_first/' "$positive"
mutate other_option '/(h27 /s/x0_present/x0_absent/' "$positive"
mutate capture 's/b0_num/x0_width/g' "$positive"
mutate bad_condition '/^  match /s/f_value > /f_value < /' "$positive"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model width 's/x0_width = (4/x0_width = (3/' "$scalar"
bad_model alternate 's/x0_width = (8/x0_width = (0/' "$positive"
bad_model tag_type 's/f_value : Int/f_value : Bool/' "$positive"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Word filters controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 413c43bcb9deea88103d0f9db76049040653b18947881662ad5ba35ba5018eaa ]
    grep -q '^total 2804 .* filtered 2 open 58$' "$tmp/out"
    echo 'Matched the ordered list of 58 open Norito statements.'
fi
