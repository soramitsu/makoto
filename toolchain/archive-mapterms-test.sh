#!/bin/sh
# Check both header reads, independent candidate widths and the single pair update, including rejected key and value arms.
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
    "$derive" archive-coverage-v135 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* mapterms 1 open 0$' "$tmp/out"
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

structure m_coder.T_Span where
  f_start : Int
  f_end : Int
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

structure m_list.T_Iter where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_pos : Int
  f_end : Int
  f_left : Int
  f_map : Bool
deriving DecidableEq

structure m_list.T_Pair where
  f_key : MakotoPkg.m_coder.T_Span
  f_value : MakotoPkg.m_coder.T_Span
deriving DecidableEq

def m_coder.sf_candidate (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_child : Bool) : Int :=
  @ite Int (((((0 : Int) ≤ x0_at) ∧ (((1 : Int) ≤ x0_n) ∧ (x0_n ≤ (10 : Int)))) ∧ (((x0_at + x0_n) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end x0_n x0_compact (18446744073709551615 : Int) x0_child)) (Classical.propDecidable _) (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) (-1 : Int)

def m_list.sf_child (x0_data : List Int) (x0_it : MakotoPkg.m_list.T_Iter) (x0_at : Int) (x0_span : MakotoPkg.m_coder.T_Span) : Prop :=
  ((x0_at < x0_span.f_start) ∧ ((x0_span.f_start ≤ x0_span.f_end) ∧ ((x0_span.f_end ≤ x0_it.f_end) ∧ (x0_it.f_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at x0_span.f_start (Makoto.toBool (x0_it.f_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (x0_span.f_end - x0_span.f_start))

def m_list.sf_final_position (x0_it : MakotoPkg.m_list.T_Iter) (x0_next : Int) : Prop :=
  ((0 : Int) ≤ x0_next) ∧ (((x0_it.f_left = (1 : Int)) → (x0_next = x0_it.f_end)) ∧ ((¬(x0_it.f_left = (1 : Int))) → (x0_next < x0_it.f_end)))

def m_list.sf_advanced (x0_before : MakotoPkg.m_list.T_Iter) (x0_after : MakotoPkg.m_list.T_Iter) (x0_next : Int) : Prop :=
  (((((x0_after.f_pos = x0_next) ∧ ((x0_after.f_left + (1 : Int)) = x0_before.f_left)) ∧ (x0_after.f_layout = x0_before.f_layout)) ∧ ((x0_after.f_map = true) ↔ (x0_before.f_map = true))) ∧ (x0_after.f_end = x0_before.f_end)) ∧ (MakotoPkg.m_list.sf_final_position x0_before x0_next)

def m_list.sf_child_end (x0_data : List Int) (x0_it : MakotoPkg.m_list.T_Iter) (x0_at : Int) (x0_n : Int) : Int :=
  if (MakotoPkg.m_coder.sf_candidate x0_data x0_at x0_it.f_end x0_n (Makoto.toBool (x0_it.f_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) true) < (0 : Int) then (-1 : Int) else ((x0_at + x0_n) + (MakotoPkg.m_coder.sf_candidate x0_data x0_at x0_it.f_end x0_n (Makoto.toBool (x0_it.f_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) true))

end MakotoPkg
'
defs=$base
empty="∀ (x0_bytes : List Int) (x0_items : MakotoPkg.m_list.T_Iter) (t6_0 : Int) (t7_0 : Int) (t8_0 : MakotoPkg.m_coder.T_Layout) (cr13 : Option MakotoPkg.m_coder.T_Span) (t9_0 : Option MakotoPkg.m_coder.T_Span) (t11_0 : Option MakotoPkg.m_list.T_Pair),
  (h14 : t6_0 = x0_items.f_pos) →
  (h16 : t7_0 = x0_items.f_end) →
  (h18 : t8_0 = x0_items.f_layout) →
  (h20 : match cr13 with | some b0_span => ((((t6_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t7_0))) ∧ (t7_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t6_0 b0_span.f_start (Makoto.toBool (t8_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t6_0 t7_0 (Makoto.toBool (t8_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h21 : t9_0 = cr13) →
  (h22 : (Option.isSome t9_0) = false) →
  (h23 : t11_0 = (none : Option MakotoPkg.m_list.T_Pair)) →
  match t11_0 with | some b0_e => ((((x0_items.f_map = true) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_list.sf_advanced x0_items x0_items b0_e.f_value.f_end)) | none => ((x0_items = x0_items) ∧ (((¬(x0_items.f_map = true)) ∨ (x0_items.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (∃ b3_second : Int, (((1 : Int) ≤ b3_second) ∧ (b3_second < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position x0_items (MakotoPkg.m_list.sf_child_end x0_bytes x0_items (MakotoPkg.m_list.sf_child_end x0_bytes x0_items x0_items.f_pos b2_width) b3_second)))))))"
claim 0 empty "$empty"
failed="∀ (x0_bytes : List Int) (x0_items : MakotoPkg.m_list.T_Iter) (t6_0 : Int) (t7_0 : Int) (t8_0 : MakotoPkg.m_coder.T_Layout) (cr13 : Option MakotoPkg.m_coder.T_Span) (t9_0 : Option MakotoPkg.m_coder.T_Span) (x0_read : MakotoPkg.m_coder.T_Span) (t10_0 : MakotoPkg.m_coder.T_Span) (x0_key : MakotoPkg.m_coder.T_Span) (t12_0 : Int) (t13_0 : Int) (t14_0 : MakotoPkg.m_coder.T_Layout) (cr22 : Option MakotoPkg.m_coder.T_Span) (t15_0 : Option MakotoPkg.m_coder.T_Span) (x0_value : MakotoPkg.m_coder.T_Span) (t17_0 : Int) (cr25 : Bool) (t18_0 : Bool) (t19_0 : Bool) (t20_0 : Option MakotoPkg.m_list.T_Pair),
  (h14 : t6_0 = x0_items.f_pos) →
  (h16 : t7_0 = x0_items.f_end) →
  (h18 : t8_0 = x0_items.f_layout) →
  (h20 : match cr13 with | some b0_span => ((((t6_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t7_0))) ∧ (t7_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t6_0 b0_span.f_start (Makoto.toBool (t8_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t6_0 t7_0 (Makoto.toBool (t8_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h21 : t9_0 = cr13) →
  (h22 : (Option.isSome t9_0) = true) →
  (h23 : ((Option.isSome t9_0) = true) → (t9_0 = (some x0_read))) →
  (h25 : ((Option.isSome t9_0) = true) → (t10_0 = x0_read)) →
  (h27 : x0_key = t10_0) →
  (h29 : t12_0 = x0_key.f_end) →
  (h31 : t13_0 = x0_items.f_end) →
  (h33 : t14_0 = x0_items.f_layout) →
  (h35 : match cr22 with | some b0_span => ((((t12_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t13_0))) ∧ (t13_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t12_0 b0_span.f_start (Makoto.toBool (t14_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t12_0 t13_0 (Makoto.toBool (t14_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h36 : t15_0 = cr22) →
  (h38 : t15_0 = (some x0_value)) →
  (h40 : t17_0 = x0_value.f_end) →
  (h42 : (cr25 = true) ↔ (MakotoPkg.m_list.sf_final_position x0_items t17_0)) →
  (h43 : t18_0 = cr25) →
  (h44 : t19_0 = (!t18_0)) →
  (h45 : t19_0 = true) →
  (h46 : t20_0 = (none : Option MakotoPkg.m_list.T_Pair)) →
  match t20_0 with | some b0_e => ((((x0_items.f_map = true) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_list.sf_advanced x0_items x0_items b0_e.f_value.f_end)) | none => ((x0_items = x0_items) ∧ (((¬(x0_items.f_map = true)) ∨ (x0_items.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (∃ b3_second : Int, (((1 : Int) ≤ b3_second) ∧ (b3_second < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position x0_items (MakotoPkg.m_list.sf_child_end x0_bytes x0_items (MakotoPkg.m_list.sf_child_end x0_bytes x0_items x0_items.f_pos b2_width) b3_second)))))))"
claim 0 failed "$failed"
pair="∀ (x0_bytes : List Int) (x0_items : MakotoPkg.m_list.T_Iter) (t0_0 : Bool) (t1_0 : Bool) (t2_0 : Bool) (t2_2 : Bool) (t6_0 : Int) (t7_0 : Int) (t8_0 : MakotoPkg.m_coder.T_Layout) (cr13 : Option MakotoPkg.m_coder.T_Span) (t9_0 : Option MakotoPkg.m_coder.T_Span) (x0_read : MakotoPkg.m_coder.T_Span) (t10_0 : MakotoPkg.m_coder.T_Span) (x0_key : MakotoPkg.m_coder.T_Span) (t12_0 : Int) (t13_0 : Int) (t14_0 : MakotoPkg.m_coder.T_Layout) (cr22 : Option MakotoPkg.m_coder.T_Span) (t15_0 : Option MakotoPkg.m_coder.T_Span) (x0_value : MakotoPkg.m_coder.T_Span) (t17_0 : Int) (cr25 : Bool) (t18_0 : Bool) (t19_0 : Bool) (t21_0 : Int) (x1_it : MakotoPkg.m_list.T_Iter) (t22_0 : Int) (t23_0 : Int) (x2_it : MakotoPkg.m_list.T_Iter) (t24_0 : MakotoPkg.m_list.T_Pair) (t16_0 : Option MakotoPkg.m_list.T_Pair) (t16_1 : Option MakotoPkg.m_list.T_Pair) (x0_after : MakotoPkg.m_list.T_Iter) (t16_2 : Option MakotoPkg.m_list.T_Pair),
  (h3 : t0_0 = x0_items.f_map) →
  (h4 : t1_0 = (!t0_0)) →
  (h6 : (t1_0 = true) → (t2_0 = true)) →
  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →
  (h13 : t2_2 = false) →
  (h14 : t6_0 = x0_items.f_pos) →
  (h16 : t7_0 = x0_items.f_end) →
  (h18 : t8_0 = x0_items.f_layout) →
  (h20 : match cr13 with | some b0_span => ((((t6_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t7_0))) ∧ (t7_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t6_0 b0_span.f_start (Makoto.toBool (t8_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t6_0 t7_0 (Makoto.toBool (t8_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h21 : t9_0 = cr13) →
  (h22 : (Option.isSome t9_0) = true) →
  (h23 : ((Option.isSome t9_0) = true) → (t9_0 = (some x0_read))) →
  (h25 : ((Option.isSome t9_0) = true) → (t10_0 = x0_read)) →
  (h27 : x0_key = t10_0) →
  (h29 : t12_0 = x0_key.f_end) →
  (h31 : t13_0 = x0_items.f_end) →
  (h33 : t14_0 = x0_items.f_layout) →
  (h35 : match cr22 with | some b0_span => ((((t12_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t13_0))) ∧ (t13_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t12_0 b0_span.f_start (Makoto.toBool (t14_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t12_0 t13_0 (Makoto.toBool (t14_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h36 : t15_0 = cr22) →
  (h38 : ((Option.isSome t15_0) = true) → (t15_0 = (some x0_value))) →
  (h40 : ((Option.isSome t15_0) = true) → (t17_0 = x0_value.f_end)) →
  (h42 : ((Option.isSome t15_0) = true) → ((cr25 = true) ↔ (MakotoPkg.m_list.sf_final_position x0_items t17_0))) →
  (h43 : ((Option.isSome t15_0) = true) → (t18_0 = cr25)) →
  (h44 : ((Option.isSome t15_0) = true) → (t19_0 = (!t18_0))) →
  (h45 : ((Option.isSome t15_0) = true) → (t19_0 = false)) →
  (h46 : ((Option.isSome t15_0) = true) → (t21_0 = x0_value.f_end)) →
  (h48 : ((Option.isSome t15_0) = true) → (x1_it = ({ x0_items with f_pos := t21_0 }))) →
  (h50 : ((Option.isSome t15_0) = true) → (t22_0 = x1_it.f_left)) →
  (h52 : ((Option.isSome t15_0) = true) → (t23_0 = (t22_0 - (1 : Int)))) →
  (h54 : ((Option.isSome t15_0) = true) → (x2_it = ({ x1_it with f_left := t23_0 }))) →
  (h56 : ((Option.isSome t15_0) = true) → (t24_0 = ({ f_key := x0_key, f_value := x0_value } : MakotoPkg.m_list.T_Pair))) →
  (h58 : ((Option.isSome t15_0) = true) → (t16_0 = (some t24_0))) →
  (h60 : ((Option.isSome t15_0) = false) → (t16_1 = (none : Option MakotoPkg.m_list.T_Pair))) →
  (h62 : ((Option.isSome t15_0) = true) → (x0_after = x2_it)) →
  (h63 : ((Option.isSome t15_0) = false) → (x0_after = x0_items)) →
  (h64 : ((Option.isSome t15_0) = true) → (t16_2 = t16_0)) →
  (h65 : ((Option.isSome t15_0) = false) → (t16_2 = t16_1)) →
  match t16_2 with | some b0_e => ((((x0_items.f_map = true) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_list.sf_advanced x0_items x0_after b0_e.f_value.f_end)) | none => ((x0_after = x0_items) ∧ (((¬(x0_after.f_map = true)) ∨ (x0_after.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (∃ b3_second : Int, (((1 : Int) ≤ b3_second) ∧ (b3_second < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position x0_after (MakotoPkg.m_list.sf_child_end x0_bytes x0_after (MakotoPkg.m_list.sf_child_end x0_bytes x0_after x0_after.f_pos b2_width) b3_second)))))))"
claim 0 pair "$pair"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate offset "$empty" '/(h14 /s/f_pos/f_end/'
mutate limit "$empty" '/(h16 /d'
mutate layout "$empty" '/(h18 /d'
mutate width "$empty" '/(h20 /s/Fixed/Dense/'
mutate size "$empty" '/(h20 /s/ - / + /'
mutate link "$empty" '/(h21 /d'
mutate present "$empty" '/(h22 /s/false/true/'
mutate captured "$empty" 's/b2_width/x0_bytes/g'
mutate shadow "$empty" 's/b3_second/b2_width/g'
mutate candidate "$empty" '/match t11_0/s/11 : Int/12 : Int/'
mutate missing_key "$failed" '/(h23 /d'
mutate conditional "$failed" '/(h25 /s/true/false/'
mutate disconnected "$failed" '/(h27 /d'
mutate value_position "$failed" '/(h29 /s/f_end/f_start/'
mutate shifted "$failed" '/(h31 /d'
mutate second_layout "$failed" '/(h33 /d'
mutate second_width "$failed" '/(h35 /s/Fixed/Dense/'
mutate missing_option "$failed" '/(h36 /d'
mutate missing_result "$failed" '/(h38 /d'
mutate invalid_end "$failed" '/(h40 /s/f_end/f_start/'
mutate direction "$failed" '/(h42 /s/↔/→/'
mutate reversed "$failed" '/(h44 /s/!t18_0/t18_0/'
mutate unchecked "$failed" '/(h45 /d'
mutate map "$pair" '/(h3 /d'
mutate map_test "$pair" '/(h4 /s/!t0_0/t0_0/'
mutate map_exit "$pair" '/(h13 /s/false/true/'
mutate guard "$pair" '/(h44 /d'
mutate negate "$pair" '/(h45 /s/false/true/'
mutate wrong_end "$pair" '/(h46 /s/f_end/f_start/'
mutate update "$pair" '/(h48 /s/f_pos/f_end/'
mutate count "$pair" '/(h50 /s/f_left/f_pos/'
mutate decrement "$pair" '/(h52 /s/1 : Int/2 : Int/'
mutate overwrite "$pair" '/(h54 /s/f_left/f_pos/'
mutate wrong_key "$pair" '/(h56 /s/x0_key/x0_value/'
mutate wrong_value "$pair" '/(h56 /s/x0_value/x0_key/'
mutate missing_pair "$pair" '/(h58 /d'
mutate missing_none "$pair" '/(h60 /d'
mutate reset "$pair" '/(h63 /d'
mutate lost "$pair" '/(h65 /d'
mutate capture "$pair" 's/b3_second/x0_value/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$pair"
    defs=$base
}
bad_schema key 's/f_key : MakotoPkg/f_value : MakotoPkg/'
bad_schema sentinel 's/(-1 : Int)/(0 : Int)/g'
bad_schema origin 's/(0 : Int) ≤ x0_at/(-1 : Int) ≤ x0_at/g'
bad_schema value 's/f_value : MakotoPkg/f_value : Other/'
bad_schema count 's/x0_after.f_left +/x0_after.f_left -/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Map entries controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 21dd347260853837f846ec52155cad2de682ec75587b1795d8b4ff781f5f09dc ]
    grep -q '^total 2804 .* mapterms 3 open 40$' "$tmp/out"
    echo 'Matched the ordered list of 40 open Norito statements.'
fi
