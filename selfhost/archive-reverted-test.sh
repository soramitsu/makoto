#!/bin/sh
# Check array effects and restored destinations after a failed field close.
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
    "$derive" archive-coverage-v119 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* reverted 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Node where
  f_at : Int
  f_parent : Int
deriving DecidableEq

structure m_coder.T_Output where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_alignment : Int
  f_pos : Int
  f_failed : Bool
  f_compact_length : Bool
  f_open : Int
deriving DecidableEq

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_effect (x0_prior : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_prior))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_prior b4_i))))

def m_coder.sf_apply (x0_prior : MakotoPkg.m_coder.T_Output) (x0_after : MakotoPkg.m_coder.T_Output) (x0_input : List Int) (x0_out : List Int) (x0_length : Bool) : Prop :=
  (((x0_after.f_layout = x0_prior.f_layout) ∧ (x0_after.f_alignment = x0_prior.f_alignment)) ∧ (x0_after.f_open = x0_prior.f_open)) ∧ (((x0_after.f_failed = true) → (((x0_after.f_pos = x0_prior.f_pos) ∧ ((x0_after.f_compact_length = true) ↔ (x0_prior.f_compact_length = true))) ∧ (x0_out = x0_input))) ∧ ((¬(x0_after.f_failed = true)) → (((¬(x0_prior.f_failed = true)) ∧ (MakotoPkg.m_coder.sf_effect x0_input x0_out x0_prior.f_pos x0_after.f_pos)) ∧ ((x0_after.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_prior.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (x0_length = true)))))))

def m_coder.sf_stride_of (x0_layout : MakotoPkg.m_coder.T_Layout) : Int :=
  (3 : Int)

def m_coder.sf_array_headers (x0_data : List Int) (x0_at : Int) (x0_count : Int) (x0_stride : Int) : Prop :=
  True

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  True

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  (4 : Int)

end MakotoPkg
'
defs=$base
array="∀ (x0_prior : MakotoPkg.m_coder.T_Output) (x0_before : List Int) (x0_bytes : List Int) (x0_error : Bool) (x0_at : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_raw : Option Int) (x0_buffer : List Int) (x0_dest : List Int) (x0_alias : Option Int) (x0_result : Option Int) (x0_code_length : Int) (x0_compact : Bool) (x0_staged : MakotoPkg.m_coder.T_Output) (x0_final : MakotoPkg.m_coder.T_Output),
  (h4 : x0_error = x0_prior.f_failed) →
  (h5 : x0_error = false) →
  (h6 : x0_at = x0_prior.f_pos) →
  (h12 : match x0_raw with | some b0_pos => ((((MakotoPkg.m_coder.sf_effect x0_before x0_buffer x0_at b0_pos) ∧ (b0_pos = (x0_at + ((Makoto.Seq.len x0_bytes) * (MakotoPkg.m_coder.sf_stride_of x0_layout))))) ∧ (MakotoPkg.m_coder.sf_array_headers x0_buffer x0_at (Makoto.Seq.len x0_bytes) (MakotoPkg.m_coder.sf_stride_of x0_layout))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_bytes))) → ((Makoto.Seq.get x0_buffer ((x0_at + ((b1_i + (1 : Int)) * (MakotoPkg.m_coder.sf_stride_of x0_layout))) - (1 : Int))) = (Makoto.Seq.get x0_bytes b1_i)))) | none => ((x0_buffer = x0_before) ∧ ((x0_at + ((Makoto.Seq.len x0_bytes) * (MakotoPkg.m_coder.sf_stride_of x0_layout))) > (Makoto.Seq.len x0_buffer)))) →
  (h13 : x0_dest = x0_buffer) →
  (h14 : x0_alias = x0_raw) →
  (h15 : x0_result = x0_alias) →
  (h17 : x0_code_length = (Makoto.Seq.len x0_bytes)) →
  (h19 : x0_compact = (decide (x0_code_length ≠ (0 : Int)))) →
  (h21 : ((x0_staged.f_layout = x0_prior.f_layout) ∧ (x0_staged.f_alignment = x0_prior.f_alignment)) ∧ (x0_staged.f_open = x0_prior.f_open)) →
  (h22 : match x0_result with | some b0_pos => (((x0_staged.f_pos = b0_pos) ∧ ((x0_staged.f_failed = true) ↔ (x0_prior.f_failed = true))) ∧ ((x0_staged.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_staged.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (x0_compact = true))))) | none => (((x0_staged.f_failed = true) ∧ (x0_staged.f_pos = x0_prior.f_pos)) ∧ ((x0_staged.f_compact_length = true) ↔ (x0_prior.f_compact_length = true)))) →
  (h23 : x0_final = x0_staged) →
  MakotoPkg.m_coder.sf_apply x0_prior x0_final x0_before x0_dest (Makoto.toBool ((Makoto.Seq.len x0_bytes) ≠ (0 : Int)))"
field="∀ (x0_prior : MakotoPkg.m_coder.T_Output) (x0_before : List Int) (x0_error : Bool) (x0_at : Int) (x0_limit : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_raw : Option Int) (x0_buffer : List Int) (x0_dest : List Int) (x0_alias : Option Int) (x0_result : Option Int) (x0_staged : MakotoPkg.m_coder.T_Output) (x0_opened : MakotoPkg.m_coder.T_Output) (x0_field : Int) (x0_final : MakotoPkg.m_coder.T_Output),
  (h4 : x0_error = x0_prior.f_failed) →
  (h5 : x0_error = false) →
  (h20 : match x0_raw with | some b0_pos => (((MakotoPkg.m_coder.sf_effect x0_before x0_buffer x0_at b0_pos) ∧ (((x0_at + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_before)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_buffer x0_at b0_pos (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.subrange x0_before (x0_at + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) x0_limit))) | none => ((x0_buffer = x0_before) ∧ (((x0_limit > (Makoto.Seq.len x0_buffer)) ∨ ((x0_at + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > x0_limit)) ∨ ((x0_at + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) ((x0_limit - x0_at) - (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_buffer))))) →
  (h21 : x0_dest = x0_buffer) →
  (h22 : x0_alias = x0_raw) →
  (h23 : x0_result = x0_alias) →
  (h27 : match x0_result with | some b0_pos => (((x0_staged.f_pos = b0_pos) ∧ ((x0_staged.f_failed = true) ↔ (x0_prior.f_failed = true))) ∧ ((x0_staged.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_staged.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (true = true))))) | none => (((x0_staged.f_failed = true) ∧ (x0_staged.f_pos = x0_prior.f_pos)) ∧ ((x0_staged.f_compact_length = true) ↔ (x0_prior.f_compact_length = true)))) →
  (h28 : x0_opened = x0_staged) →
  (h31 : x0_final = ({ x0_opened with f_open := x0_field })) →
  (x0_final.f_failed = true) → (x0_dest = x0_before)"
claim 0 array "$array"
claim 0 field "$field"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate prior '/(h5 /s/false/true/' "$array"
mutate other_position '/(h6 /s/f_pos/f_open/' "$array"
mutate no_effect '/(h12 /s/sf_effect/sf_other/' "$array"
mutate captured 's/b1_i/b0_pos/g' "$array"
mutate forgotten '/(h13 /d' "$array"
mutate missing_alias '/(h14 /d' "$array"
mutate changed_length '/(h17 /s/x0_bytes/x0_before/' "$array"
mutate changed_flag '/(h19 /s/≠/=/' "$array"
mutate no_preservation '/(h21 /d' "$array"
mutate other_layout '/(h22 /s/v_Compact/v_Dense/' "$array"
mutate lost_alias '/(h23 /d' "$array"
mutate conclusion '/^  MakotoPkg/s/≠/=/' "$array"
mutate no_flag '/(h4 /d' "$field"
mutate prior_failure '/(h5 /s/false/true/' "$field"
mutate none '/(h20 /s/x0_buffer = x0_before/x0_buffer = x0_buffer/' "$field"
mutate lost_output '/(h21 /d' "$field"
mutate other_option '/(h22 /d' "$field"
mutate failed '/(h27 /s/f_failed = true/f_failed = false/' "$field"
mutate dropped '/(h28 /d' "$field"
mutate field '/(h31 /s/f_open/f_failed/' "$field"
mutate changed_goal '/^  (x0_final/s/f_failed/f_compact_length/' "$field"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$array"
    defs=$base
}
bad_model stutter 's/x0_out = x0_input/x0_out = x0_out/'
bad_model wrong_flag 's/x0_length = true/x0_length = false/'
bad_model wrong_scope 's/f_open : Int/f_open : Bool/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Failed transitions controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = a4285a707bbbe92e4f22b4de93f05a5632de0f52c3e131c6323f6c8e3945c97d ]
    grep -q '^total 2804 .* reverted 2 open 66$' "$tmp/out"
    echo 'Matched the ordered list of 66 open Norito statements.'
fi
