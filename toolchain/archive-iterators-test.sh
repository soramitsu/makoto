#!/bin/sh
# Check count layout, minimum width for lists and maps, exact boundary on an empty collection, and all room predicates.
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
    "$derive" archive-coverage-v136 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* iterators 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Word where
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

def m_list.sf_room (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_map : Bool) (x0_left : Int) (x0_pos : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_left) ∧ ((x0_pos + (x0_left * (if x0_map = true then ((2 : Int) * (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) else (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) ≤ x0_end)) ∧ ((x0_left ≠ (0 : Int)) ∨ (x0_pos = x0_end))

def m_list.sf_opened (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_map : Bool) (x0_result_it : Option MakotoPkg.m_list.T_Iter) : Prop :=
  match x0_result_it with | some b0_it => (((((((x0_at < b0_it.f_pos) ∧ ((b0_it.f_pos ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (b0_it.f_end = x0_end)) ∧ ((b0_it.f_map = true) ↔ (x0_map = true))) ∧ (b0_it.f_layout = x0_layout)) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at b0_it.f_pos (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) b0_it.f_left)) ∧ (MakotoPkg.m_list.sf_room x0_layout x0_map b0_it.f_left b0_it.f_pos x0_end)) | none => (¬(∃ b5_n : Int, (((1 : Int) ≤ b5_n) ∧ (b5_n < (11 : Int))) ∧ (MakotoPkg.m_list.sf_room x0_layout x0_map (MakotoPkg.m_coder.sf_candidate x0_data x0_at x0_end b5_n (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) false) (x0_at + b5_n) x0_end)))

end MakotoPkg
'
defs=$base
reject="∀ (x0_bytes : List Int) (x0_at : Int) (x0_end : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_map : Bool) (cr0 : Option MakotoPkg.m_coder.T_Word) (t0_0 : Option MakotoPkg.m_coder.T_Word) (x0_count : MakotoPkg.m_coder.T_Word) (cr2 : Int) (t2_0 : Int) (x0_min_prefix : Int) (t3_0 : Int) (t3_1 : Int) (t3_2 : Int) (x0_min_entry : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int) (t7_0 : Int) (t8_0 : Int) (t9_0 : Bool) (t10_0 : Bool) (t11_0 : Int) (t12_0 : Bool) (t14_0 : Int) (t15_0 : Bool) (t13_0 : Bool) (t13_1 : Bool) (t13_2 : Bool) (t10_1 : Bool) (t10_2 : Bool) (t16_0 : Option MakotoPkg.m_list.T_Iter),
  (h5 : match cr0 with | some b0_w => ((((x0_at ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ x0_end)) ∧ (x0_end ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_at b0_w.f_next (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_at x0_end (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (18446744073709551615 : Int) false))) →
  (h6 : t0_0 = cr0) →
  (h8 : t0_0 = (some x0_count)) →
  (h12 : cr2 = (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (0 : Int)))) →
  (h13 : t2_0 = cr2) →
  (h14 : x0_min_prefix = t2_0) →
  (h17 : (x0_map = true) → (t3_0 = ((2 : Int) * x0_min_prefix))) →
  (h19 : (x0_map = false) → (t3_1 = x0_min_prefix)) →
  (h21 : (x0_map = true) → (t3_2 = t3_0)) →
  (h22 : (x0_map = false) → (t3_2 = t3_1)) →
  (h23 : x0_min_entry = t3_2) →
  (h25 : t4_0 = x0_count.f_value) →
  (h27 : t5_0 = x0_count.f_next) →
  (h29 : t6_0 = (x0_end - t5_0)) →
  (h31 : t7_0 = (t6_0 / x0_min_entry)) →
  (h33 : t8_0 = t7_0) →
  (h35 : t9_0 = (decide (t4_0 > t8_0))) →
  (h37 : (t9_0 = true) → (t10_0 = true)) →
  (h38 : (t9_0 = false) → (t11_0 = x0_count.f_value)) →
  (h40 : (t9_0 = false) → (t12_0 = (decide (t11_0 = (0 : Int))))) →
  (h42 : (t9_0 = false) → ((t12_0 = true) → (t14_0 = x0_count.f_next))) →
  (h44 : (t9_0 = false) → ((t12_0 = true) → (t15_0 = (decide (t14_0 ≠ x0_end))))) →
  (h45 : (t9_0 = false) → ((t12_0 = true) → (t13_0 = t15_0))) →
  (h46 : (t9_0 = false) → ((t12_0 = false) → (t13_1 = false))) →
  (h47 : (t9_0 = false) → ((t12_0 = true) → (t13_2 = t13_0))) →
  (h48 : (t9_0 = false) → ((t12_0 = false) → (t13_2 = t13_1))) →
  (h49 : (t9_0 = false) → (t10_1 = t13_2)) →
  (h50 : (t9_0 = true) → (t10_2 = t10_0)) →
  (h51 : (t9_0 = false) → (t10_2 = t10_1)) →
  (h52 : t10_2 = true) →
  (h53 : t16_0 = (none : Option MakotoPkg.m_list.T_Iter)) →
  MakotoPkg.m_list.sf_opened x0_bytes x0_at x0_end x0_layout x0_map t16_0"
claim 0 reject "$reject"
accept="∀ (x0_bytes : List Int) (x0_at : Int) (x0_end : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_map : Bool) (cr0 : Option MakotoPkg.m_coder.T_Word) (t0_0 : Option MakotoPkg.m_coder.T_Word) (x0_count : MakotoPkg.m_coder.T_Word) (cr2 : Int) (t2_0 : Int) (x0_min_prefix : Int) (t3_0 : Int) (t3_1 : Int) (t3_2 : Int) (x0_min_entry : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int) (t7_0 : Int) (t8_0 : Int) (t9_0 : Bool) (t10_0 : Bool) (t11_0 : Int) (t12_0 : Bool) (t14_0 : Int) (t15_0 : Bool) (t13_0 : Bool) (t13_1 : Bool) (t13_2 : Bool) (t10_1 : Bool) (t10_2 : Bool) (t17_0 : Int) (t18_0 : Int) (t19_0 : MakotoPkg.m_list.T_Iter) (t1_0 : Option MakotoPkg.m_list.T_Iter) (t1_1 : Option MakotoPkg.m_list.T_Iter) (t1_2 : Option MakotoPkg.m_list.T_Iter),
  (h5 : match cr0 with | some b0_w => ((((x0_at ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ x0_end)) ∧ (x0_end ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_at b0_w.f_next (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_at x0_end (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (18446744073709551615 : Int) false))) →
  (h6 : t0_0 = cr0) →
  (h8 : ((Option.isSome t0_0) = true) → (t0_0 = (some x0_count))) →
  (h12 : ((Option.isSome t0_0) = true) → (cr2 = (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (0 : Int))))) →
  (h13 : ((Option.isSome t0_0) = true) → (t2_0 = cr2)) →
  (h14 : ((Option.isSome t0_0) = true) → (x0_min_prefix = t2_0)) →
  (h17 : ((Option.isSome t0_0) = true) → ((x0_map = true) → (t3_0 = ((2 : Int) * x0_min_prefix)))) →
  (h19 : ((Option.isSome t0_0) = true) → ((x0_map = false) → (t3_1 = x0_min_prefix))) →
  (h21 : ((Option.isSome t0_0) = true) → ((x0_map = true) → (t3_2 = t3_0))) →
  (h22 : ((Option.isSome t0_0) = true) → ((x0_map = false) → (t3_2 = t3_1))) →
  (h23 : ((Option.isSome t0_0) = true) → (x0_min_entry = t3_2)) →
  (h25 : ((Option.isSome t0_0) = true) → (t4_0 = x0_count.f_value)) →
  (h27 : ((Option.isSome t0_0) = true) → (t5_0 = x0_count.f_next)) →
  (h29 : ((Option.isSome t0_0) = true) → (t6_0 = (x0_end - t5_0))) →
  (h31 : ((Option.isSome t0_0) = true) → (t7_0 = (t6_0 / x0_min_entry))) →
  (h33 : ((Option.isSome t0_0) = true) → (t8_0 = t7_0)) →
  (h35 : ((Option.isSome t0_0) = true) → (t9_0 = (decide (t4_0 > t8_0)))) →
  (h37 : ((Option.isSome t0_0) = true) → ((t9_0 = true) → (t10_0 = true))) →
  (h38 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → (t11_0 = x0_count.f_value))) →
  (h40 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → (t12_0 = (decide (t11_0 = (0 : Int)))))) →
  (h42 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → ((t12_0 = true) → (t14_0 = x0_count.f_next)))) →
  (h44 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → ((t12_0 = true) → (t15_0 = (decide (t14_0 ≠ x0_end)))))) →
  (h45 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → ((t12_0 = true) → (t13_0 = t15_0)))) →
  (h46 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → ((t12_0 = false) → (t13_1 = false)))) →
  (h47 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → ((t12_0 = true) → (t13_2 = t13_0)))) →
  (h48 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → ((t12_0 = false) → (t13_2 = t13_1)))) →
  (h49 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → (t10_1 = t13_2))) →
  (h50 : ((Option.isSome t0_0) = true) → ((t9_0 = true) → (t10_2 = t10_0))) →
  (h51 : ((Option.isSome t0_0) = true) → ((t9_0 = false) → (t10_2 = t10_1))) →
  (h52 : ((Option.isSome t0_0) = true) → (t10_2 = false)) →
  (h53 : ((Option.isSome t0_0) = true) → (t17_0 = x0_count.f_next)) →
  (h55 : ((Option.isSome t0_0) = true) → (t18_0 = x0_count.f_value)) →
  (h57 : ((Option.isSome t0_0) = true) → (t19_0 = ({ f_layout := x0_layout, f_pos := t17_0, f_end := x0_end, f_left := t18_0, f_map := x0_map } : MakotoPkg.m_list.T_Iter))) →
  (h59 : ((Option.isSome t0_0) = true) → (t1_0 = (some t19_0))) →
  (h61 : ((Option.isSome t0_0) = false) → (t1_1 = (none : Option MakotoPkg.m_list.T_Iter))) →
  (h63 : ((Option.isSome t0_0) = true) → (t1_2 = t1_0)) →
  (h64 : ((Option.isSome t0_0) = false) → (t1_2 = t1_1)) →
  MakotoPkg.m_list.sf_opened x0_bytes x0_at x0_end x0_layout x0_map t1_2"
claim 0 accept "$accept"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate count_layout "$reject" '/(h5 /s/v_Dense/v_Fixed/g'
mutate count_limit "$reject" '/(h5 /s/18446744073709551615/255/'
mutate alias "$reject" '/(h6 /d'
mutate missing "$reject" '/(h8 /d'
mutate fixed "$reject" '/(h12 /s/8 : Int/7 : Int/'
mutate width "$reject" '/(h12 /s/0 : Int/128 : Int/'
mutate layout "$reject" '/(h12 /s/v_Fixed/v_Dense/'
mutate link "$reject" '/(h14 /d'
mutate pair "$reject" '/(h17 /s/2 : Int/1 : Int/'
mutate single "$reject" '/(h19 /d'
mutate selected "$reject" '/(h21 /d'
mutate other "$reject" '/(h22 /d'
mutate count "$reject" '/(h25 /s/f_value/f_next/'
mutate next "$reject" '/(h27 /s/f_next/f_value/'
mutate remainder "$reject" '/(h29 /s/ - / + /'
mutate divisor "$reject" '/(h31 /s/x0_min_entry/x0_min_prefix/'
mutate compare "$reject" '/(h35 /s/ > / ≥ /'
mutate overflow "$reject" '/(h37 /d'
mutate zero "$reject" '/(h40 /s/0 : Int/1 : Int/'
mutate trailing "$reject" '/(h44 /s/≠/=/'
mutate absent "$reject" '/(h46 /s/false))/true))/'
mutate left "$reject" '/(h50 /d'
mutate right "$reject" '/(h51 /d'
mutate guard "$reject" '/(h52 /s/true/false/'
mutate no_result "$reject" '/(h53 /d'
mutate wrong_arm "$accept" '/(h8 /s/true/false/'
mutate index "$accept" '/(h53 /s/f_next/f_value/'
mutate left_count "$accept" '/(h55 /s/f_value/f_next/'
mutate end "$accept" '/(h57 /s/x0_end/x0_at/'
mutate some "$accept" '/(h59 /d'
mutate none "$accept" '/(h61 /d'
mutate chosen "$accept" '/(h63 /d'
mutate omitted "$accept" '/(h64 /d'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$accept"
    defs=$base
}
bad_schema record 's/f_left : Int/f_left : Bool/'
bad_schema layout 's/v_Dense/v_Other/'
bad_schema factor 's/(2 : Int) \*/(1 : Int) */'
bad_schema required 's/x0_left ≠/x0_left =/'
bad_schema negative 's/(0 : Int) ≤ x0_left/(-1 : Int) ≤ x0_left/'
bad_schema invalid 's/(-1 : Int)/(0 : Int)/g'
bad_schema adjusted 's/x0_at + b5_n/x0_at - b5_n/'
bad_schema omitted_width 's/(11 : Int)/(10 : Int)/g'
bad_schema capture 's/b5_n/x0_at/g'
bad_schema prefix 's/sf_candidate x0_data/sf_other x0_data/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Collection initialization controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 6077a1c6a3357aaf1012ab362d534e1177501d0613cecbd0655101434e5ea0b5 ]
    grep -q '^total 2804 .* iterators 2 open 38$' "$tmp/out"
    echo 'Matched the ordered list of 38 open Norito statements.'
fi
