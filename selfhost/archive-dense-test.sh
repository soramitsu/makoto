#!/bin/sh
# Check the actual sequence of reads, byte widths, final positions and state preservation on failure.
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
    "$derive" archive-coverage-v138 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* dense 1 open 0$' "$tmp/out"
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
items="∀ (x0_bytes : List Int) (t0_0 : MakotoPkg.m_coder.T_Layout) (cr2 : Option MakotoPkg.m_list.T_Iter) (t1_0 : Option MakotoPkg.m_list.T_Iter) (x0_value : MakotoPkg.m_list.T_Iter) (t2_0 : MakotoPkg.m_list.T_Iter) (x0_items : MakotoPkg.m_list.T_Iter) (cr7 : Option MakotoPkg.m_coder.T_Span) (cw7_0 : MakotoPkg.m_list.T_Iter) (x1_it : MakotoPkg.m_list.T_Iter) (t3_0 : Option MakotoPkg.m_coder.T_Span) (x0_a : Option MakotoPkg.m_coder.T_Span) (cr9 : Option MakotoPkg.m_coder.T_Span) (cw9_0 : MakotoPkg.m_list.T_Iter) (x2_it : MakotoPkg.m_list.T_Iter) (t4_0 : Option MakotoPkg.m_coder.T_Span) (x0_b : Option MakotoPkg.m_coder.T_Span) (cr11 : Option MakotoPkg.m_coder.T_Span) (cw11_0 : MakotoPkg.m_list.T_Iter) (x0_after : MakotoPkg.m_list.T_Iter) (t5_0 : Option MakotoPkg.m_coder.T_Span) (x0_done : Option MakotoPkg.m_coder.T_Span),
  (h1 : x0_bytes = ([(2 : Int), (0 : Int), (1 : Int), (121 : Int)] : List Int)) →
  (h3 : t0_0 = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h5 : MakotoPkg.m_list.sf_opened x0_bytes (0 : Int) (4 : Int) t0_0 false cr2) →
  (h6 : t1_0 = cr2) →
  (h7 : (Option.isSome t1_0) = true) →
  (h8 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_value))) →
  (h10 : ((Option.isSome t1_0) = true) → (t2_0 = x0_value)) →
  (h12 : x0_items = t2_0) →
  (h16 : match cr7 with | some b0_span => (((¬(x0_items.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x0_items cw7_0 b0_span.f_end)) | none => ((cw7_0 = x0_items) ∧ (((cw7_0.f_map = true) ∨ (cw7_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw7_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw7_0 cw7_0.f_pos b2_width))))))) →
  (h17 : x1_it = cw7_0) →
  (h18 : t3_0 = cr7) →
  (h19 : x0_a = t3_0) →
  (h23 : match cr9 with | some b0_span => (((¬(x1_it.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x1_it x1_it.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x1_it cw9_0 b0_span.f_end)) | none => ((cw9_0 = x1_it) ∧ (((cw9_0.f_map = true) ∨ (cw9_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw9_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw9_0 cw9_0.f_pos b2_width))))))) →
  (h24 : x2_it = cw9_0) →
  (h25 : t4_0 = cr9) →
  (h26 : x0_b = t4_0) →
  (h30 : match cr11 with | some b0_span => (((¬(x2_it.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x2_it x2_it.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x2_it cw11_0 b0_span.f_end)) | none => ((cw11_0 = x2_it) ∧ (((cw11_0.f_map = true) ∨ (cw11_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw11_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw11_0 cw11_0.f_pos b2_width))))))) →
  (h31 : x0_after = cw11_0) →
  (h32 : t5_0 = cr11) →
  (h33 : x0_done = t5_0) →
  (x0_a = (some ({ f_start := (2 : Int), f_end := (2 : Int) } : MakotoPkg.m_coder.T_Span))) ∧ (x0_b = (some ({ f_start := (3 : Int), f_end := (4 : Int) } : MakotoPkg.m_coder.T_Span)))"
claim 0 items "$items"
done="∀ (x0_bytes : List Int) (t0_0 : MakotoPkg.m_coder.T_Layout) (cr2 : Option MakotoPkg.m_list.T_Iter) (t1_0 : Option MakotoPkg.m_list.T_Iter) (x0_value : MakotoPkg.m_list.T_Iter) (t2_0 : MakotoPkg.m_list.T_Iter) (x0_items : MakotoPkg.m_list.T_Iter) (cr7 : Option MakotoPkg.m_coder.T_Span) (cw7_0 : MakotoPkg.m_list.T_Iter) (x1_it : MakotoPkg.m_list.T_Iter) (t3_0 : Option MakotoPkg.m_coder.T_Span) (x0_a : Option MakotoPkg.m_coder.T_Span) (cr9 : Option MakotoPkg.m_coder.T_Span) (cw9_0 : MakotoPkg.m_list.T_Iter) (x2_it : MakotoPkg.m_list.T_Iter) (t4_0 : Option MakotoPkg.m_coder.T_Span) (x0_b : Option MakotoPkg.m_coder.T_Span) (cr11 : Option MakotoPkg.m_coder.T_Span) (cw11_0 : MakotoPkg.m_list.T_Iter) (x0_after : MakotoPkg.m_list.T_Iter) (t5_0 : Option MakotoPkg.m_coder.T_Span) (x0_done : Option MakotoPkg.m_coder.T_Span),
  (h1 : x0_bytes = ([(2 : Int), (0 : Int), (1 : Int), (121 : Int)] : List Int)) →
  (h3 : t0_0 = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h5 : MakotoPkg.m_list.sf_opened x0_bytes (0 : Int) (4 : Int) t0_0 false cr2) →
  (h6 : t1_0 = cr2) →
  (h7 : (Option.isSome t1_0) = true) →
  (h8 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_value))) →
  (h10 : ((Option.isSome t1_0) = true) → (t2_0 = x0_value)) →
  (h12 : x0_items = t2_0) →
  (h16 : match cr7 with | some b0_span => (((¬(x0_items.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x0_items cw7_0 b0_span.f_end)) | none => ((cw7_0 = x0_items) ∧ (((cw7_0.f_map = true) ∨ (cw7_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw7_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw7_0 cw7_0.f_pos b2_width))))))) →
  (h17 : x1_it = cw7_0) →
  (h18 : t3_0 = cr7) →
  (h19 : x0_a = t3_0) →
  (h23 : match cr9 with | some b0_span => (((¬(x1_it.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x1_it x1_it.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x1_it cw9_0 b0_span.f_end)) | none => ((cw9_0 = x1_it) ∧ (((cw9_0.f_map = true) ∨ (cw9_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw9_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw9_0 cw9_0.f_pos b2_width))))))) →
  (h24 : x2_it = cw9_0) →
  (h25 : t4_0 = cr9) →
  (h26 : x0_b = t4_0) →
  (h30 : match cr11 with | some b0_span => (((¬(x2_it.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x2_it x2_it.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x2_it cw11_0 b0_span.f_end)) | none => ((cw11_0 = x2_it) ∧ (((cw11_0.f_map = true) ∨ (cw11_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw11_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw11_0 cw11_0.f_pos b2_width))))))) →
  (h31 : x0_after = cw11_0) →
  (h32 : t5_0 = cr11) →
  (h33 : x0_done = t5_0) →
  (x0_done = (none : Option MakotoPkg.m_coder.T_Span)) ∧ (x0_after.f_left = (0 : Int))"
claim 0 "done" "$done"
empty="∀ (x0_empty : List Int) (t6_0 : MakotoPkg.m_coder.T_Layout) (cr17 : Option MakotoPkg.m_list.T_Iter) (t7_0 : Option MakotoPkg.m_list.T_Iter) (x0_exact : Option MakotoPkg.m_list.T_Iter) (t8_0 : MakotoPkg.m_coder.T_Layout) (cr20 : Option MakotoPkg.m_list.T_Iter) (t9_0 : Option MakotoPkg.m_list.T_Iter) (x0_trailing : Option MakotoPkg.m_list.T_Iter),
  (h37 : x0_empty = ([(0 : Int), (7 : Int)] : List Int)) →
  (h39 : t6_0 = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h41 : MakotoPkg.m_list.sf_opened x0_empty (0 : Int) (1 : Int) t6_0 false cr17) →
  (h42 : t7_0 = cr17) →
  (h43 : x0_exact = t7_0) →
  (h45 : t8_0 = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h47 : MakotoPkg.m_list.sf_opened x0_empty (0 : Int) (2 : Int) t8_0 false cr20) →
  (h48 : t9_0 = cr20) →
  (h49 : x0_trailing = t9_0) →
  (x0_exact ≠ (none : Option MakotoPkg.m_list.T_Iter)) ∧ (x0_trailing = (none : Option MakotoPkg.m_list.T_Iter))"
claim 0 empty "$empty"
first="∀ (x0_bytes : List Int) (t0_0 : MakotoPkg.m_coder.T_Layout) (cr2 : Option MakotoPkg.m_list.T_Iter) (t1_0 : Option MakotoPkg.m_list.T_Iter) (x0_items : MakotoPkg.m_list.T_Iter) (t2_0 : MakotoPkg.m_list.T_Iter) (x0_good : MakotoPkg.m_list.T_Iter) (cr7 : Option MakotoPkg.m_list.T_Pair) (cw7_0 : MakotoPkg.m_list.T_Iter) (x1_good : MakotoPkg.m_list.T_Iter) (t3_0 : Option MakotoPkg.m_list.T_Pair) (x0_entry : Option MakotoPkg.m_list.T_Pair),
  (h1 : x0_bytes = ([(1 : Int), (1 : Int), (255 : Int), (1 : Int), (17 : Int), (33 : Int)] : List Int)) →
  (h3 : t0_0 = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h5 : MakotoPkg.m_list.sf_opened x0_bytes (0 : Int) (5 : Int) t0_0 true cr2) →
  (h6 : t1_0 = cr2) →
  (h7 : (Option.isSome t1_0) = true) →
  (h8 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_items))) →
  (h10 : ((Option.isSome t1_0) = true) → (t2_0 = x0_items)) →
  (h12 : x0_good = t2_0) →
  (h16 : match cr7 with | some b0_e => ((((x0_good.f_map = true) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_good x0_good.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_good b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_list.sf_advanced x0_good cw7_0 b0_e.f_value.f_end)) | none => ((cw7_0 = x0_good) ∧ (((¬(cw7_0.f_map = true)) ∨ (cw7_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (∃ b3_second : Int, (((1 : Int) ≤ b3_second) ∧ (b3_second < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw7_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw7_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw7_0 cw7_0.f_pos b2_width) b3_second)))))))) →
  (h17 : x1_good = cw7_0) →
  (h18 : t3_0 = cr7) →
  (h19 : x0_entry = t3_0) →
  x0_entry = (some ({ f_key := ({ f_start := (2 : Int), f_end := (3 : Int) } : MakotoPkg.m_coder.T_Span), f_value := ({ f_start := (4 : Int), f_end := (5 : Int) } : MakotoPkg.m_coder.T_Span) } : MakotoPkg.m_list.T_Pair))"
claim 0 first "$first"
invalid="∀ (x0_bytes : List Int) (t4_0 : MakotoPkg.m_coder.T_Layout) (cr11 : Option MakotoPkg.m_list.T_Iter) (t5_0 : Option MakotoPkg.m_list.T_Iter) (x0s1_it : MakotoPkg.m_list.T_Iter) (t6_0 : MakotoPkg.m_list.T_Iter) (x0_bad : MakotoPkg.m_list.T_Iter) (cr16 : Option MakotoPkg.m_list.T_Pair) (cw16_0 : MakotoPkg.m_list.T_Iter) (x1_bad : MakotoPkg.m_list.T_Iter) (t7_0 : Option MakotoPkg.m_list.T_Pair) (x0_rejected : Option MakotoPkg.m_list.T_Pair),
  (h1 : x0_bytes = ([(1 : Int), (1 : Int), (255 : Int), (1 : Int), (17 : Int), (33 : Int)] : List Int)) →
  (h22 : t4_0 = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h24 : MakotoPkg.m_list.sf_opened x0_bytes (0 : Int) (6 : Int) t4_0 true cr11) →
  (h25 : t5_0 = cr11) →
  (h26 : (Option.isSome t5_0) = true) →
  (h27 : ((Option.isSome t5_0) = true) → (t5_0 = (some x0s1_it))) →
  (h29 : ((Option.isSome t5_0) = true) → (t6_0 = x0s1_it)) →
  (h31 : x0_bad = t6_0) →
  (h35 : match cr16 with | some b0_e => ((((x0_bad.f_map = true) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_bad x0_bad.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_bad b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_list.sf_advanced x0_bad cw16_0 b0_e.f_value.f_end)) | none => ((cw16_0 = x0_bad) ∧ (((¬(cw16_0.f_map = true)) ∨ (cw16_0.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (∃ b3_second : Int, (((1 : Int) ≤ b3_second) ∧ (b3_second < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position cw16_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw16_0 (MakotoPkg.m_list.sf_child_end x0_bytes cw16_0 cw16_0.f_pos b2_width) b3_second)))))))) →
  (h36 : x1_bad = cw16_0) →
  (h37 : t7_0 = cr16) →
  (h38 : x0_rejected = t7_0) →
  ((x0_rejected = (none : Option MakotoPkg.m_list.T_Pair)) ∧ (x1_bad.f_pos = (1 : Int))) ∧ (x1_bad.f_left = (1 : Int))"
claim 0 invalid "$invalid"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate swapped "$items" '/(h1 /s/(0 : Int), (1 : Int)/(1 : Int), (0 : Int)/'
mutate count "$items" '/(h1 /s/2 : Int/1 : Int/'
mutate marker "$items" '/(h1 /s/0 : Int/128 : Int/'
mutate byte "$items" '/(h1 /s/121 : Int/256 : Int/'
mutate width "$items" '/(h3 /s/Dense/Compact/'
mutate offset "$items" '/(h5 /s/0 : Int/1 : Int/'
mutate flag "$items" '/(h5 /s/false/true/'
mutate guard "$items" '/(h7 /d'
mutate link "$items" '/(h10 /d'
mutate first "$items" '/(h16 /s/f_pos/f_end/g'
mutate next "$items" '/(h17 /s/cw7_0/cw9_0/'
mutate body "$items" '/(h23 /s/f_end/f_start/g'
mutate first_start "$items" '/x0_a = (some/s/f_start := (2/f_start := (1/'
mutate first_end "$items" '/x0_a = (some/s/f_end := (2/f_end := (3/'
mutate last "$done" '/(h30 /d'
mutate remaining "$done" '/f_left = (0 : Int))$/s/0 : Int/1 : Int/'
mutate post "$done" '/(h31 /s/cw11_0/cw7_0/'
mutate empty "$empty" '/(h37 /s/0 : Int/1 : Int/'
mutate trailing "$empty" '/(h47 /s/2 : Int/1 : Int/'
mutate offset_empty "$empty" '/(h41 /s/0 : Int/2 : Int/'
mutate loose "$first" '/(h5 /s/5 : Int/6 : Int/'
mutate key "$first" '/x0_entry = (some/s/f_start := (2/f_start := (1/'
mutate value "$first" '/x0_entry = (some/s/f_end := (5/f_end := (4/'
mutate map_ok "$first" '/(h16 /s/f_key/f_value/g'
mutate boundary "$invalid" '/(h24 /s/6 : Int/5 : Int/'
mutate map_failure "$invalid" '/(h35 /d'
mutate consumed "$invalid" '/x0_rejected = (none/s/f_pos = (1/f_pos = (3/'
mutate rollback "$invalid" '/x0_rejected = (none/s/f_left = (1/f_left = (0/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$first"
    defs=$base
}
bad_schema type 's/f_key : MakotoPkg/f_key : Other/'
bad_schema sentinel 's/(-1 : Int)/(0 : Int)/g'
bad_schema origin 's/(0 : Int) ≤ x0_at/(-1 : Int) ≤ x0_at/g'
bad_schema mode 's/Compact/Dense/g'
bad_schema count 's/x0_after.f_left +/x0_after.f_left -/'
bad_schema rooms 's/x0_left ≠/x0_left =/'
bad_schema exact 's/x0_next = x0_it.f_end/x0_next ≤ x0_it.f_end/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Concrete collections controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 83545c350a6a2b4549a23d84b114118f936c9502ce5c6043307dab2442f13adc ]
    grep -q '^total 2804 .* dense 5 open 31$' "$tmp/out"
    echo 'Matched the ordered list of 31 open Norito statements.'
fi
