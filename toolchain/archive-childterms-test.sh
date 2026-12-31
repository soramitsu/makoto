#!/bin/sh
# Recover child reads, canonical candidate boundaries and both state transitions from the supplied definitions and branch guards.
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
    "$derive" archive-coverage-v134 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* childterms 1 open 0$' "$tmp/out"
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
invalid="∀ (x0_bytes : List Int) (x0_items : MakotoPkg.m_list.T_Iter) (t5_0 : Int) (t6_0 : Int) (t7_0 : MakotoPkg.m_coder.T_Layout) (cr12 : Option MakotoPkg.m_coder.T_Span) (t8_0 : Option MakotoPkg.m_coder.T_Span) (x0_read : MakotoPkg.m_coder.T_Span) (t10_0 : Int) (cr15 : Bool) (t11_0 : Bool) (t12_0 : Bool) (t13_0 : Option MakotoPkg.m_coder.T_Span),
  (h13 : t5_0 = x0_items.f_pos) →
  (h15 : t6_0 = x0_items.f_end) →
  (h17 : t7_0 = x0_items.f_layout) →
  (h19 : match cr12 with | some b0_span => ((((t5_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t6_0))) ∧ (t6_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t5_0 b0_span.f_start (Makoto.toBool (t7_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t5_0 t6_0 (Makoto.toBool (t7_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h20 : t8_0 = cr12) →
  (h22 : t8_0 = (some x0_read)) →
  (h24 : t10_0 = x0_read.f_end) →
  (h26 : (cr15 = true) ↔ (MakotoPkg.m_list.sf_final_position x0_items t10_0)) →
  (h27 : t11_0 = cr15) →
  (h28 : t12_0 = (!t11_0)) →
  (h29 : t12_0 = true) →
  (h30 : t13_0 = (none : Option MakotoPkg.m_coder.T_Span)) →
  match t13_0 with | some b0_span => (((¬(x0_items.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x0_items x0_items b0_span.f_end)) | none => ((x0_items = x0_items) ∧ (((x0_items.f_map = true) ∨ (x0_items.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position x0_items (MakotoPkg.m_list.sf_child_end x0_bytes x0_items x0_items.f_pos b2_width))))))"
claim 0 invalid "$invalid"
advance="∀ (x0_bytes : List Int) (x0_items : MakotoPkg.m_list.T_Iter) (t0_0 : Bool) (t1_0 : Bool) (t1_2 : Bool) (t5_0 : Int) (t6_0 : Int) (t7_0 : MakotoPkg.m_coder.T_Layout) (cr12 : Option MakotoPkg.m_coder.T_Span) (t8_0 : Option MakotoPkg.m_coder.T_Span) (x0_read : MakotoPkg.m_coder.T_Span) (t10_0 : Int) (cr15 : Bool) (t11_0 : Bool) (t12_0 : Bool) (t14_0 : Int) (x1_it : MakotoPkg.m_list.T_Iter) (t15_0 : Int) (t16_0 : Int) (x2_it : MakotoPkg.m_list.T_Iter) (t9_0 : Option MakotoPkg.m_coder.T_Span) (t9_1 : Option MakotoPkg.m_coder.T_Span) (x0_after : MakotoPkg.m_list.T_Iter) (t9_2 : Option MakotoPkg.m_coder.T_Span),
  (h3 : t0_0 = x0_items.f_map) →
  (h5 : (t0_0 = true) → (t1_0 = true)) →
  (h10 : (t0_0 = true) → (t1_2 = t1_0)) →
  (h12 : t1_2 = false) →
  (h13 : t5_0 = x0_items.f_pos) →
  (h15 : t6_0 = x0_items.f_end) →
  (h17 : t7_0 = x0_items.f_layout) →
  (h19 : match cr12 with | some b0_span => ((((t5_0 < b0_span.f_start) ∧ ((b0_span.f_start ≤ b0_span.f_end) ∧ (b0_span.f_end ≤ t6_0))) ∧ (t6_0 ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes t5_0 b0_span.f_start (Makoto.toBool (t7_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_span.f_end - b0_span.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes t5_0 t6_0 (Makoto.toBool (t7_0 ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h20 : t8_0 = cr12) →
  (h22 : ((Option.isSome t8_0) = true) → (t8_0 = (some x0_read))) →
  (h24 : ((Option.isSome t8_0) = true) → (t10_0 = x0_read.f_end)) →
  (h26 : ((Option.isSome t8_0) = true) → ((cr15 = true) ↔ (MakotoPkg.m_list.sf_final_position x0_items t10_0))) →
  (h27 : ((Option.isSome t8_0) = true) → (t11_0 = cr15)) →
  (h28 : ((Option.isSome t8_0) = true) → (t12_0 = (!t11_0))) →
  (h29 : ((Option.isSome t8_0) = true) → (t12_0 = false)) →
  (h30 : ((Option.isSome t8_0) = true) → (t14_0 = x0_read.f_end)) →
  (h32 : ((Option.isSome t8_0) = true) → (x1_it = ({ x0_items with f_pos := t14_0 }))) →
  (h34 : ((Option.isSome t8_0) = true) → (t15_0 = x1_it.f_left)) →
  (h36 : ((Option.isSome t8_0) = true) → (t16_0 = (t15_0 - (1 : Int)))) →
  (h38 : ((Option.isSome t8_0) = true) → (x2_it = ({ x1_it with f_left := t16_0 }))) →
  (h40 : ((Option.isSome t8_0) = true) → (t9_0 = (some x0_read))) →
  (h42 : ((Option.isSome t8_0) = false) → (t9_1 = (none : Option MakotoPkg.m_coder.T_Span))) →
  (h44 : ((Option.isSome t8_0) = true) → (x0_after = x2_it)) →
  (h45 : ((Option.isSome t8_0) = false) → (x0_after = x0_items)) →
  (h46 : ((Option.isSome t8_0) = true) → (t9_2 = t9_0)) →
  (h47 : ((Option.isSome t8_0) = false) → (t9_2 = t9_1)) →
  match t9_2 with | some b0_span => (((¬(x0_items.f_map = true)) ∧ (MakotoPkg.m_list.sf_child x0_bytes x0_items x0_items.f_pos b0_span)) ∧ (MakotoPkg.m_list.sf_advanced x0_items x0_after b0_span.f_end)) | none => ((x0_after = x0_items) ∧ (((x0_after.f_map = true) ∨ (x0_after.f_left = (0 : Int))) ∨ (¬(∃ b2_width : Int, (((1 : Int) ≤ b2_width) ∧ (b2_width < (11 : Int))) ∧ (MakotoPkg.m_list.sf_final_position x0_after (MakotoPkg.m_list.sf_child_end x0_bytes x0_after x0_after.f_pos b2_width))))))"
claim 0 advance "$advance"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate offset "$invalid" '/(h13 /s/f_pos/f_end/'
mutate limit "$invalid" '/(h15 /d'
mutate layout "$invalid" '/(h17 /d'
mutate width "$invalid" '/(h19 /s/Fixed/Dense/'
mutate size "$invalid" '/(h19 /s/ - / + /'
mutate link "$invalid" '/(h20 /d'
mutate absent "$invalid" '/(h22 /d'
mutate start "$invalid" '/(h24 /s/f_end/f_start/'
mutate direction "$invalid" '/(h26 /s/↔/→/'
mutate reversed "$invalid" '/(h28 /s/!t11_0/t11_0/'
mutate unchecked "$invalid" '/(h29 /d'
mutate captured "$invalid" 's/b2_width/x0_read/g'
mutate candidate "$invalid" '/match t13_0/s/11 : Int/12 : Int/'
mutate map "$advance" '/(h3 /d'
mutate map_exit "$advance" '/(h12 /s/false/true/'
mutate alias "$advance" '/(h26 /d'
mutate guard "$advance" '/(h28 /d'
mutate negate "$advance" '/(h29 /s/false/true/'
mutate wrong_end "$advance" '/(h30 /s/f_end/f_start/'
mutate update "$advance" '/(h32 /s/f_pos/f_end/'
mutate count "$advance" '/(h34 /s/f_left/f_pos/'
mutate decrement "$advance" '/(h36 /s/1 : Int/2 : Int/'
mutate overwrite "$advance" '/(h38 /s/f_left/f_pos/'
mutate missing_span "$advance" '/(h40 /d'
mutate wrong_absence "$advance" '/(h42 /d'
mutate reset "$advance" '/(h45 /d'
mutate lost "$advance" '/(h47 /d'
mutate binding "$advance" 's/b0_span/x0_read/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$advance"
    defs=$base
}
bad_schema record 's/f_left : Int/f_left : Bool/'
bad_schema layout 's/v_Dense/v_Other/'
bad_schema width 's/(128 : Int)/(129 : Int)/g'
bad_schema sentinel 's/(-1 : Int)/(0 : Int)/g'
bad_schema lower 's/(0 : Int) ≤ x0_next/(1 : Int) ≤ x0_next/'
bad_schema exact_end 's/x0_next = x0_it.f_end/x0_next ≤ x0_it.f_end/'
bad_schema child 's/x0_at < x0_span.f_start/x0_at ≤ x0_span.f_start/'
bad_schema limit 's/x0_n ≤ (10 : Int)/x0_n ≤ (11 : Int)/'
bad_schema count 's/x0_after.f_left +/x0_after.f_left -/'
bad_schema shadow 's/x0_before/x0_after/g'
bad_schema other_candidate 's/sf_candidate x0_data/sf_other x0_data/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Sequence entries controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 11e71924959b70cdaffce3163a3aade5dd872539c4376c7d1bcfb429ac4b2ddd ]
    grep -q '^total 2804 .* childterms 2 open 43$' "$tmp/out"
    echo 'Matched the ordered list of 43 open Norito statements.'
fi
