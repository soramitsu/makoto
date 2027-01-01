#!/bin/sh
# Check the preceding byte update and unchanged payload span through successful and rejected writes.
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
    "$derive" archive-coverage-v128 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* tagstore 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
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

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$base
store="∀ (x0_initial : List Int) (x0_offset : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_present : Bool) (x0_data : List Int) (x0_start : Int) (x0_result : Option Int) (x0_written : List Int) (x0_buffer : List Int) (x0_alias : Option Int) (x0_field : Option Int) (x0_end : Int) (x0_pos : Int) (x0_one : Int) (x0_zero : Int) (x0_flag : Int) (x0_stored : List Int) (x0_yes : Option Int) (x0_no : Option Int) (x0_output : List Int) (x0_answer : Option Int),
  (h2 : ((0 : Int) ≤ x0_offset) ∧ (x0_offset ≤ (18446744073709551615 : Int))) →
  (h8 : x0_start = (x0_offset + (1 : Int))) →
  (h11 : ((0 : Int) ≤ (Makoto.Seq.len x0_written)) ∧ (((Makoto.Seq.len x0_written) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_written)) → (((0 : Int) ≤ (Makoto.Seq.get x0_written w0)) ∧ ((Makoto.Seq.get x0_written w0) ≤ (255 : Int))))))) →
  (h13 : match x0_result with | some b0_end => ((MakotoPkg.m_coder.sf_wrote x0_initial x0_written x0_start b0_end) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_written x0_start b0_end (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_data)) | none => ((x0_written = x0_initial) ∧ ((x0_start + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_data))) > (Makoto.Seq.len x0_written)))) →
  (h14 : x0_buffer = x0_written) →
  (h15 : x0_alias = x0_result) →
  (h16 : x0_field = x0_alias) →
  (h19 : ((Option.isSome x0_field) = true) → (x0_field = (some x0_end))) →
  (h21 : ((Option.isSome x0_field) = true) → (x0_pos = x0_offset)) →
  (h23 : ((Option.isSome x0_field) = true) → (x0_pos < (Makoto.Seq.len x0_buffer))) →
  (h25 : ((Option.isSome x0_field) = true) → ((x0_present = true) → (x0_one = (1 : Int)))) →
  (h27 : ((Option.isSome x0_field) = true) → ((x0_present = false) → (x0_zero = (0 : Int)))) →
  (h29 : ((Option.isSome x0_field) = true) → ((x0_present = true) → (x0_flag = x0_one))) →
  (h30 : ((Option.isSome x0_field) = true) → ((x0_present = false) → (x0_flag = x0_zero))) →
  (h31 : ((Option.isSome x0_field) = true) → (x0_stored = (Makoto.Seq.update x0_buffer x0_pos x0_flag))) →
  (h33 : ((Option.isSome x0_field) = true) → (x0_yes = (some x0_end))) →
  (h35 : ((Option.isSome x0_field) = false) → (x0_no = (none : Option Int))) →
  (h37 : ((Option.isSome x0_field) = true) → (x0_output = x0_stored)) →
  (h38 : ((Option.isSome x0_field) = false) → (x0_output = x0_buffer)) →
  (h39 : ((Option.isSome x0_field) = true) → (x0_answer = x0_yes)) →
  (h40 : ((Option.isSome x0_field) = false) → (x0_answer = x0_no)) →
  match x0_answer with | some b0_end => ((((MakotoPkg.m_coder.sf_wrote x0_initial x0_output x0_offset b0_end) ∧ (x0_offset < b0_end)) ∧ ((Makoto.Seq.get x0_output x0_offset) = (if x0_present = true then (1 : Int) else (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_output (x0_offset + (1 : Int)) b0_end (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_data)) | none => ((x0_output = x0_initial) ∧ (((x0_offset + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_data))) > (Makoto.Seq.len x0_output)))"
claim 0 store "$store"
mutate() {
    changed=$(printf '%s\n' "$store" | sed "$2")
    [ "$changed" != "$store" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate negative '/(h2 /d'
mutate gap '/(h8 /s/1 : Int/2 : Int/'
mutate missing_domain '/(h11 /d'
mutate wrong_mode '/(h13 /s/Fixed/Dense/g'
mutate extent '/(h13 /s/ > / ≥ /'
mutate link '/(h14 /d'
mutate other_option '/(h16 /d'
mutate end '/(h19 /s/x0_end/x0_start/'
mutate overwritten '/(h21 /s/x0_offset/x0_start/'
mutate missing_bound '/(h23 /d'
mutate true_value '/(h25 /s/1 : Int/2 : Int/'
mutate false_value '/(h27 /s/0 : Int/1 : Int/'
mutate wrong_flag '/(h29 /s/x0_one/x0_zero/'
mutate dropped '/(h30 /d'
mutate corrupted '/(h31 /s/x0_buffer/x0_initial/'
mutate lost_end '/(h33 /d'
mutate missing_none '/(h35 /d'
mutate unchanged '/(h37 /s/x0_stored/x0_buffer/'
mutate missing_failure '/(h38 /d'
mutate output '/(h39 /s/x0_yes/x0_no/'
mutate capture 's/b0_end/x0_start/g'
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$store"
    defs=$base
}
bad_model frame 's/b4_i ≥/b4_i </'
bad_model width 's/8 : Int/4 : Int/g'
bad_model radix 's/128 : Int/127 : Int/g'
bad_model data 's/x0_end - /x0_end + /'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Tag insertion controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 872b2be42cc5739f86cd504380a40133c449aae5ecdabd66a565adbf66d37a58 ]
    grep -q '^total 2804 .* tagstore 1 open 52$' "$tmp/out"
    echo 'Matched the ordered list of 52 open Norito statements.'
fi
