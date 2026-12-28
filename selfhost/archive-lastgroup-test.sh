#!/bin/sh
# Validate the disjoint accumulator, exact group shift and terminal byte before accepting the complete compact word.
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
    "$derive" archive-coverage-v132 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* lastgroup 1 open 0$' "$tmp/out"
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

def m_coder.sf_digits (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_coder.sf_digits x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
last="∀ (x0_bytes : List Int) (x0_index : Int) (x0_limit : Int) (x0_compact : Bool) (t0_0 : Bool) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Bool) (t4_2 : Bool) (x0_cursor : Int) (x0_bits : Int) (x0_low : Int) (t7_0 : Bool) (t8_0 : Int) (x0_byte : Int) (t9_0 : Int) (x0_group : Int) (t10_0 : Bool) (t12_0 : Bool) (t11_0 : Bool) (t11_1 : Bool) (t11_2 : Bool) (t14_0 : Int) (t15_0 : Int) (t16_0 : Int) (x2_value : Int) (t17_0 : Int) (t18_0 : Int) (x2_pos : Int) (t19_0 : Bool) (t20_0 : Bool) (t22_0 : Bool) (t21_0 : Bool) (t21_1 : Bool) (t21_2 : Bool) (t24_0 : MakotoPkg.m_coder.T_Number) (t25_0 : Option MakotoPkg.m_coder.T_Number),
  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_bytes)) ∧ (((Makoto.Seq.len x0_bytes) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))))) →
  (h2 : ((0 : Int) ≤ x0_index) ∧ (x0_index ≤ (18446744073709551615 : Int))) →
  (h4 : t0_0 = (!x0_compact)) →
  (h5 : t0_0 = false) →
  (h6 : t2_0 = (Makoto.Seq.len x0_bytes)) →
  (h8 : t3_0 = (decide (x0_limit > t2_0))) →
  (h10 : (t3_0 = true) → (t4_0 = true)) →
  (h13 : (t3_0 = true) → (t4_2 = t4_0)) →
  (h15 : t4_2 = false) →
  (h24 : ((0 : Int) ≤ x0_low) ∧ (x0_low ≤ (18446744073709551615 : Int))) →
  (h25 : (x0_index ≤ x0_cursor) ∧ (x0_cursor ≤ x0_limit)) →
  (h26 : x0_bits = ((x0_cursor - x0_index) * (7 : Int))) →
  (h27 : x0_bits ≤ (63 : Int)) →
  (h28 : MakotoPkg.m_coder.sf_digits x0_bytes x0_index (x0_cursor - x0_index) (128 : Int) (128 : Int) x0_low) →
  (h29 : x0_low < (MakotoPkg.m_coder.sf_capacity (128 : Int) (x0_cursor - x0_index))) →
  (h30 : t7_0 = (decide (x0_cursor < x0_limit))) →
  (h31 : t7_0 = true) →
  (h32 : t8_0 = x0_cursor) →
  (h35 : x0_byte = (Makoto.Seq.get x0_bytes t8_0)) →
  (h36 : ((0 : Int) ≤ x0_byte) ∧ (x0_byte ≤ (255 : Int))) →
  (h37 : t9_0 = (Makoto.band (8 : Nat) false x0_byte (127 : Int))) →
  (h39 : x0_group = t9_0) →
  (h41 : t10_0 = (decide (x0_bits = (63 : Int)))) →
  (h43 : (t10_0 = true) → (t12_0 = (decide (x0_byte ≠ (1 : Int))))) →
  (h44 : (t10_0 = true) → (t11_0 = t12_0)) →
  (h45 : (t10_0 = false) → (t11_1 = false)) →
  (h46 : (t10_0 = true) → (t11_2 = t11_0)) →
  (h47 : (t10_0 = false) → (t11_2 = t11_1)) →
  (h48 : t11_2 = false) →
  (h49 : t14_0 = x0_low) →
  (h51 : t15_0 = (x0_group * (Makoto.pow2 x0_bits))) →
  (h53 : t16_0 = (Makoto.bor (64 : Nat) false t14_0 t15_0)) →
  (h55 : x2_value = t16_0) →
  (h57 : t17_0 = x0_cursor) →
  (h59 : t18_0 = (t17_0 + (1 : Int))) →
  (h61 : x2_pos = t18_0) →
  (h63 : t19_0 = (decide (x0_byte < (128 : Int)))) →
  (h64 : t19_0 = true) →
  (h65 : t20_0 = (decide (x0_bits ≠ (0 : Int)))) →
  (h67 : (t20_0 = true) → (t22_0 = (decide (x0_group = (0 : Int))))) →
  (h68 : (t20_0 = true) → (t21_0 = t22_0)) →
  (h69 : (t20_0 = false) → (t21_1 = false)) →
  (h70 : (t20_0 = true) → (t21_2 = t21_0)) →
  (h71 : (t20_0 = false) → (t21_2 = t21_1)) →
  (h72 : t21_2 = false) →
  (h73 : t24_0 = ({ f_value := x2_value, f_next := x2_pos } : MakotoPkg.m_coder.T_Number)) →
  (h75 : t25_0 = (some t24_0)) →
  match t25_0 with | some b0_num => (((x0_index < b0_num.f_next) ∧ ((b0_num.f_next ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes)))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_index b0_num.f_next x0_compact b0_num.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_index x0_limit x0_compact (18446744073709551615 : Int) false))"
claim 0 last "$last"
mutate() {
    changed=$(printf '%s\n' "$last" | sed "$2")
    [ "$changed" != "$last" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate domain '/(h1 /d'
mutate start '/(h2 /d'
mutate mode '/(h4 /d'
mutate branch '/(h5 /s/false/true/'
mutate length '/(h6 /d'
mutate oversized '/(h8 /s/x0_limit/x0_index/'
mutate bounds '/(h13 /d'
mutate unchecked '/(h15 /d'
mutate negative '/(h24 /d'
mutate position '/(h25 /d'
mutate shift '/(h26 /s/(7 : Int)/(8 : Int)/'
mutate cap '/(h27 /d'
mutate prior '/(h28 /d'
mutate overlap '/(h29 /s/ < / ≤ /'
mutate base '/(h29 /s/128 : Int/256 : Int/'
mutate truncated '/(h31 /d'
mutate byte '/(h35 /d'
mutate mask '/(h37 /s/127 : Int/126 : Int/'
mutate tenth '/(h43 /s/1 : Int/2 : Int/'
mutate overflowing '/(h48 /d'
mutate low '/(h49 /s/x0_low/x0_index/'
mutate high '/(h51 /s/x0_bits/x0_cursor/'
mutate narrow '/(h53 /s/64 : Nat/32 : Nat/'
mutate operation '/(h53 /s/Makoto.bor/Makoto.band/'
mutate output '/(h55 /d'
mutate base_offset '/(h57 /d'
mutate extra '/(h59 /s/1 : Int/2 : Int/'
mutate cursor '/(h61 /d'
mutate marker '/(h63 /s/128 : Int/129 : Int/'
mutate ongoing '/(h64 /d'
mutate redundant '/(h72 /d'
mutate value '/(h73 /s/x2_value/x0_low/'
mutate answer '/(h75 /d'
mutate wrong_type 's/x2_pos : Int/x2_pos : Bool/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$last"
    defs=$base
}
bad_schema record 's/f_next : Int/f_next : Bool/'
bad_schema marker 's/x0_marker +/x0_marker -/'
bad_schema scale 's/x0_radix \*/x0_radix +/'
bad_schema width 's/(128 : Int)/(127 : Int)/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Final compact group controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5f9266cd65ad29a675226b68efb86b6a66c56ad90af39ae0bf08d57d4c10b16f ]
    grep -q '^total 2804 .* lastgroup 1 open 46$' "$tmp/out"
    echo 'Matched the ordered list of 46 open Norito statements.'
fi
