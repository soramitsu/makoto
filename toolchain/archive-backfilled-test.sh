#!/bin/sh
# Verify the reserved width, backward copy, its exact frame and the prefix placement on both layout branches.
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
    "$derive" archive-coverage-v133 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* backfilled 1 open 0$' "$tmp/out"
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
write="∀ (x0_prev : List Int) (x0_offset : Int) (x0_limit : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (t0_0 : MakotoPkg.m_coder.T_Layout) (t1_0 : Bool) (t2_0 : Int) (t2_1 : Int) (t2_2 : Int) (x0_space : Int) (x0_start : Int) (x0_length : Int) (t9_0 : MakotoPkg.m_coder.T_Layout) (t10_0 : Bool) (t11_0 : Int) (cr21 : Int) (t12_0 : Int) (x0_width : Int) (x0_shift : Int) (t13_0 : Int) (cr25 : Bool) (t14_0 : Bool) (t15_0 : Bool) (t17_0 : Bool) (x1_out : List Int) (x1_pos : Int) (t18_0 : Bool) (x3_out : List Int) (t25_0 : Int) (cr44 : Option Int) (cw44_0 : List Int) (x0_final : List Int) (t26_0 : Option Int) (x0_written : Option Int) (t28_0 : Int) (t27_0 : Option Int) (t27_1 : Option Int) (t27_2 : Option Int),
  (h2 : ((0 : Int) ≤ x0_offset) ∧ (x0_offset ≤ (18446744073709551615 : Int))) →
  (h4 : t0_0 = MakotoPkg.m_coder.T_Layout.v_Fixed) →
  (h5 : t1_0 = (decide (x0_mode = t0_0))) →
  (h7 : (t1_0 = true) → (t2_0 = (8 : Int))) →
  (h9 : (t1_0 = false) → (t2_1 = (1 : Int))) →
  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →
  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →
  (h13 : x0_space = t2_2) →
  (h27 : x0_start = (x0_offset + x0_space)) →
  (h29 : x0_length = (x0_limit - x0_start)) →
  (h30 : ((0 : Int) ≤ x0_length) ∧ (x0_length ≤ (18446744073709551615 : Int))) →
  (h31 : t9_0 = MakotoPkg.m_coder.T_Layout.v_Fixed) →
  (h32 : t10_0 = (decide (x0_mode ≠ t9_0))) →
  (h33 : t11_0 = x0_length) →
  (h37 : cr21 = (if t10_0 = true then (MakotoPkg.m_coder.sf_groups t11_0) else (8 : Int))) →
  (h38 : t12_0 = cr21) →
  (h39 : x0_width = t12_0) →
  (h41 : x0_shift = (x0_width - x0_space)) →
  (h42 : ((0 : Int) ≤ x0_shift) ∧ (x0_shift ≤ (18446744073709551615 : Int))) →
  (h43 : t13_0 = (Makoto.Seq.len x0_prev)) →
  (h45 : (cr25 = true) ↔ ((x0_limit + x0_shift) ≤ t13_0)) →
  (h46 : t14_0 = cr25) →
  (h47 : t15_0 = (!t14_0)) →
  (h48 : t15_0 = false) →
  (h49 : t17_0 = (decide (x0_shift ≠ (0 : Int)))) →
  (h55 : (t17_0 = true) → ((Makoto.Seq.len x1_out) = (Makoto.Seq.len x0_prev))) →
  (h56 : (t17_0 = true) → ((x0_start ≤ x1_pos) ∧ (x1_pos ≤ x0_limit))) →
  (h57 : (t17_0 = true) → (MakotoPkg.m_coder.sf_wrote x0_prev x1_out (x1_pos + x0_shift) (x0_limit + x0_shift))) →
  (h58 : (t17_0 = true) → (∀ b1_index : Int, ((x1_pos ≤ b1_index) ∧ (b1_index < x0_limit)) → ((Makoto.Seq.get x1_out (b1_index + x0_shift)) = (Makoto.Seq.get x0_prev b1_index)))) →
  (h59 : (t17_0 = true) → (t18_0 = (decide (x1_pos > x0_start)))) →
  (h60 : (t17_0 = true) → (t18_0 = false)) →
  (h61 : (t17_0 = true) → (x3_out = x1_out)) →
  (h62 : (t17_0 = false) → (x3_out = x0_prev)) →
  (h63 : t25_0 = x0_length) →
  (h67 : (Makoto.Seq.len cw44_0) = (Makoto.Seq.len x3_out)) →
  (h68 : match cr44 with | some b0_stop => (((MakotoPkg.m_coder.sf_wrote x3_out cw44_0 x0_offset b0_stop) ∧ (b0_stop = (x0_offset + (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups t25_0))))) ∧ (MakotoPkg.m_coder.sf_prefix cw44_0 x0_offset b0_stop (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) t25_0)) | none => ((cw44_0 = x3_out) ∧ ((x0_offset + (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups t25_0))) > (Makoto.Seq.len cw44_0)))) →
  (h69 : x0_final = cw44_0) →
  (h70 : t26_0 = cr44) →
  (h71 : x0_written = t26_0) →
  (h74 : ((Option.isSome x0_written) = true) → (t28_0 = (x0_limit + x0_shift))) →
  (h76 : ((Option.isSome x0_written) = true) → (t27_0 = (some t28_0))) →
  (h78 : ((Option.isSome x0_written) = false) → (t27_1 = (none : Option Int))) →
  (h80 : ((Option.isSome x0_written) = true) → (t27_2 = t27_0)) →
  (h81 : ((Option.isSome x0_written) = false) → (t27_2 = t27_1)) →
  match t27_2 with | some b0_stop => (((MakotoPkg.m_coder.sf_wrote x0_prev x0_final x0_offset b0_stop) ∧ (((x0_offset + (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_prev)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_final x0_offset b0_stop (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.subrange x0_prev (x0_offset + (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) x0_limit))) | none => ((x0_final = x0_prev) ∧ (((x0_limit > (Makoto.Seq.len x0_final)) ∨ ((x0_offset + (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > x0_limit)) ∨ ((x0_offset + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) ((x0_limit - x0_offset) - (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_final))))"
claim 0 write "$write"
mutate() {
    changed=$(printf '%s\n' "$write" | sed "$2")
    [ "$changed" != "$write" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate start '/(h2 /d'
mutate mode '/(h4 /s/Fixed/Dense/'
mutate short '/(h7 /s/8 : Int/4 : Int/'
mutate long '/(h9 /s/1 : Int/2 : Int/'
mutate omitted '/(h12 /d'
mutate reserve '/(h13 /d'
mutate interval '/(h27 /s/x0_space/x0_width/'
mutate size '/(h29 /s/x0_start/x0_offset/'
mutate negative '/(h30 /d'
mutate misplaced '/(h32 /s/≠/=/'
mutate payload '/(h33 /s/x0_length/x0_limit/'
mutate width '/(h37 /s/(8 : Int)/(7 : Int)/'
mutate unknown '/(h39 /d'
mutate delta '/(h41 /s/ - / + /'
mutate backwards '/(h42 /d'
mutate array '/(h43 /s/x0_prev/x1_out/'
mutate capacity '/(h45 /s/ + / - /'
mutate alias '/(h46 /d'
mutate inverted '/(h47 /s/!t14_0/t14_0/'
mutate decision '/(h48 /d'
mutate zero '/(h49 /s/(0 : Int)/(1 : Int)/'
mutate overlap '/(h56 /s/x0_start/x0_offset/'
mutate moved_frame '/(h57 /s/x0_shift/x0_space/'
mutate absent_copy '/(h58 /d'
mutate lost_byte '/(h58 /s/ ≤ / < /'
mutate wrong_shift '/(h58 /s/x0_shift/x0_width/'
mutate capture '/(h58 /s/b1_index/x1_pos/g'
mutate exit '/(h59 /s/x0_start/x0_limit/'
mutate test '/(h60 /d'
mutate unchanged '/(h61 /s/x1_out/x0_prev/'
mutate unshifted '/(h62 /d'
mutate encoded_size '/(h63 /d'
mutate write_frame '/(h68 /s/x3_out/x1_out/'
mutate write_count '/(h68 /s/8 : Int/9 : Int/g'
mutate write_failure '/(h68 /s/ > / ≥ /'
mutate alias_end '/(h69 /d'
mutate read_result '/(h71 /d'
mutate end '/(h74 /s/x0_shift/x0_width/'
mutate some '/(h76 /d'
mutate none '/(h78 /d'
mutate output '/(h80 /s/t27_0/t27_1/'
mutate subrange '/match t27_2/s/Makoto.Seq.subrange x0_prev/Makoto.Seq.subrange x0_final/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$write"
    defs=$base
}
bad_schema frame 's/b4_i ≥/b4_i </'
bad_schema width 's/8 : Int/4 : Int/g'
bad_schema radix 's/128 : Int/127 : Int/g'
bad_schema data 's/x0_end - /x0_end + /'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Completed field controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fcec42e86338163957281823bc05f258d0ec425f38a3c0380c02fa91647e5dd1 ]
    grep -q '^total 2804 .* backfilled 1 open 45$' "$tmp/out"
    echo 'Matched the ordered list of 45 open Norito statements.'
fi
