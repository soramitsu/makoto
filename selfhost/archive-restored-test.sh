#!/bin/sh
# Check the width split, range guards and signed conversion on both reads and writes.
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
    "$derive" archive-coverage-v125 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* restored 1 open 0$' "$tmp/out"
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

structure m_coder.T_Signed where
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

def m_coder.sf_signed_word (x0_bits : Int) (x0_width : Int) : Int :=
  if x0_bits < (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int)))) then x0_bits else (x0_bits - ((2 : Int) * (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int))))))

end MakotoPkg
'
defs=$base
read_word="∀ (x0_bytes : List Int) (x0_start : Int) (x0_limit : Int) (x0_size : Int) (x0_tmp4 : Option MakotoPkg.m_coder.T_Number) (x0_tmp5 : Option MakotoPkg.m_coder.T_Number) (x0_word : MakotoPkg.m_coder.T_Number) (x0_tmp7 : Int) (x0_tmp8 : Int) (x0_tmp9 : Int) (x0_tmp10 : Int) (x0_tmp11 : Int) (x0_tmp12 : Int) (x0_tmp13 : Int) (x0_tmp14 : Int) (x0_tmp15 : Int) (x0_tmp16 : Int) (x0_tmp17 : Int) (x0_tmp18 : Int) (x0_payload : Int) (x0_tmp20 : Int) (x0_tmp21 : MakotoPkg.m_coder.T_Signed) (x0_tmp22 : Option MakotoPkg.m_coder.T_Signed) (x0_tmp23 : Option MakotoPkg.m_coder.T_Signed) (x0_tmp24 : Option MakotoPkg.m_coder.T_Signed),
  (h6 : match x0_tmp4 with | some b0_result => (((((((x0_start ≤ b0_result.f_next) ∧ (b0_result.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_word_width x0_size)) ∧ (b0_result.f_next = (x0_start + x0_size))) ∧ (b0_result.f_value = (MakotoPkg.m_coder.sf_le_value x0_bytes x0_start x0_size))) ∧ (b0_result.f_value < (MakotoPkg.m_coder.sf_capacity (256 : Int) x0_size))) | none => (((¬(MakotoPkg.m_coder.sf_word_width x0_size)) ∨ (x0_limit > (Makoto.Seq.len x0_bytes))) ∨ ((x0_start + x0_size) > x0_limit))) →
  (h7 : x0_tmp5 = x0_tmp4) →
  (h9 : ((Option.isSome x0_tmp5) = true) → (x0_tmp5 = (some x0_word))) →
  (h10 : ((Option.isSome x0_tmp5) = true) → ((((0 : Int) ≤ x0_word.f_value) ∧ (x0_word.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_word.f_next) ∧ (x0_word.f_next ≤ (18446744073709551615 : Int))))) →
  (h12 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (1 : Int)) → (x0_tmp7 = x0_word.f_value))) →
  (h14 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (1 : Int)) → (x0_tmp8 = (((x0_tmp7 + (128 : Int)) % (256 : Int)) - (128 : Int))))) →
  (h16 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (1 : Int)) → (x0_tmp9 = x0_tmp8))) →
  (h18 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (2 : Int)) → (x0_tmp10 = x0_word.f_value))) →
  (h20 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (2 : Int)) → (x0_tmp11 = (((x0_tmp10 + (32768 : Int)) % (65536 : Int)) - (32768 : Int))))) →
  (h22 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (2 : Int)) → (x0_tmp12 = x0_tmp11))) →
  (h24 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (4 : Int)) → (x0_tmp13 = x0_word.f_value))) →
  (h26 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (4 : Int)) → (x0_tmp14 = (((x0_tmp13 + (2147483648 : Int)) % (4294967296 : Int)) - (2147483648 : Int))))) →
  (h28 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (4 : Int)) → (x0_tmp15 = x0_tmp14))) →
  (h30 : ((Option.isSome x0_tmp5) = true) → (((¬(x0_size = (1 : Int))) ∧ ((¬(x0_size = (2 : Int))) ∧ (¬(x0_size = (4 : Int))))) → (x0_tmp16 = x0_word.f_value))) →
  (h32 : ((Option.isSome x0_tmp5) = true) → (((¬(x0_size = (1 : Int))) ∧ ((¬(x0_size = (2 : Int))) ∧ (¬(x0_size = (4 : Int))))) → (x0_tmp17 = (((x0_tmp16 + (9223372036854775808 : Int)) % (18446744073709551616 : Int)) - (9223372036854775808 : Int))))) →
  (h34 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (1 : Int)) → (x0_tmp18 = x0_tmp9))) →
  (h35 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (2 : Int)) → (x0_tmp18 = x0_tmp12))) →
  (h36 : ((Option.isSome x0_tmp5) = true) → ((x0_size = (4 : Int)) → (x0_tmp18 = x0_tmp15))) →
  (h37 : ((Option.isSome x0_tmp5) = true) → (((¬(x0_size = (1 : Int))) ∧ ((¬(x0_size = (2 : Int))) ∧ (¬(x0_size = (4 : Int))))) → (x0_tmp18 = x0_tmp17))) →
  (h38 : ((Option.isSome x0_tmp5) = true) → (x0_payload = x0_tmp18)) →
  (h40 : ((Option.isSome x0_tmp5) = true) → (x0_tmp20 = x0_word.f_next)) →
  (h42 : ((Option.isSome x0_tmp5) = true) → (x0_tmp21 = ({ f_value := x0_payload, f_next := x0_tmp20 } : MakotoPkg.m_coder.T_Signed))) →
  (h44 : ((Option.isSome x0_tmp5) = true) → (x0_tmp22 = (some x0_tmp21))) →
  (h46 : ((Option.isSome x0_tmp5) = false) → (x0_tmp23 = (none : Option MakotoPkg.m_coder.T_Signed))) →
  (h48 : ((Option.isSome x0_tmp5) = true) → (x0_tmp24 = x0_tmp22)) →
  (h49 : ((Option.isSome x0_tmp5) = false) → (x0_tmp24 = x0_tmp23)) →
  match x0_tmp24 with | some b0_result => (((((x0_start ≤ b0_result.f_next) ∧ ((b0_result.f_next ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes)))) ∧ (MakotoPkg.m_coder.sf_word_width x0_size)) ∧ (b0_result.f_next = (x0_start + x0_size))) ∧ (b0_result.f_value = (MakotoPkg.m_coder.sf_signed_word (MakotoPkg.m_coder.sf_le_value x0_bytes x0_start x0_size) x0_size))) | none => (((¬(MakotoPkg.m_coder.sf_word_width x0_size)) ∨ (x0_limit > (Makoto.Seq.len x0_bytes))) ∨ ((x0_start + x0_size) > x0_limit))"
write_word="∀ (x0_original : List Int) (x0_start : Int) (x0_size : Int) (x0_payload : Int) (x0_tmp4 : Int) (x0_tmp5 : Bool) (x0_tmp6 : Bool) (x0_tmp7 : Int) (x0_tmp8 : Bool) (x0_tmp9 : Bool) (x0_tmp10 : Bool) (x0_tmp11 : Int) (x0_tmp12 : Int) (x0_tmp13 : Int) (x0_tmp14 : Bool) (x0_tmp15 : Bool) (x0_tmp16 : Int) (x0_tmp17 : Bool) (x0_tmp18 : Bool) (x0_tmp19 : Bool) (x0_tmp20 : Int) (x0_tmp21 : Int) (x0_tmp22 : Int) (x0_tmp23 : Bool) (x0_tmp24 : Bool) (x0_tmp25 : Int) (x0_tmp26 : Bool) (x0_tmp27 : Bool) (x0_tmp28 : Bool) (x0_tmp29 : Int) (x0_tmp30 : Int) (x0_tmp31 : Int) (x0_tmp32 : Int) (x0_bits : Int) (x0_tmp34 : Option Int) (x0_tmp35 : List Int) (x0_dest : List Int) (x0_tmp37 : Option Int),
  (h4 : ((-9223372036854775808 : Int) ≤ x0_payload) ∧ (x0_payload ≤ (9223372036854775807 : Int))) →
  (h5 : (x0_size = (1 : Int)) ∨ ((x0_size = (2 : Int)) ∨ ((x0_size = (4 : Int)) ∨ (x0_size = (8 : Int))))) →
  (h6 : (x0_size = (1 : Int)) → (x0_tmp4 = (-128 : Int))) →
  (h8 : (x0_size = (1 : Int)) → (x0_tmp5 = (decide (x0_payload < x0_tmp4)))) →
  (h10 : (x0_size = (1 : Int)) → ((x0_tmp5 = true) → (x0_tmp6 = true))) →
  (h11 : (x0_size = (1 : Int)) → ((x0_tmp5 = false) → (x0_tmp7 = (127 : Int)))) →
  (h13 : (x0_size = (1 : Int)) → ((x0_tmp5 = false) → (x0_tmp8 = (decide (x0_payload > x0_tmp7))))) →
  (h14 : (x0_size = (1 : Int)) → ((x0_tmp5 = false) → (x0_tmp9 = x0_tmp8))) →
  (h15 : (x0_size = (1 : Int)) → ((x0_tmp5 = true) → (x0_tmp10 = x0_tmp6))) →
  (h16 : (x0_size = (1 : Int)) → ((x0_tmp5 = false) → (x0_tmp10 = x0_tmp9))) →
  (h17 : (x0_size = (1 : Int)) → (x0_tmp10 = false)) →
  (h18 : (x0_size = (1 : Int)) → (x0_tmp11 = (x0_payload % (256 : Int)))) →
  (h20 : (x0_size = (1 : Int)) → (x0_tmp12 = x0_tmp11)) →
  (h22 : (x0_size = (2 : Int)) → (x0_tmp13 = (-32768 : Int))) →
  (h24 : (x0_size = (2 : Int)) → (x0_tmp14 = (decide (x0_payload < x0_tmp13)))) →
  (h26 : (x0_size = (2 : Int)) → ((x0_tmp14 = true) → (x0_tmp15 = true))) →
  (h27 : (x0_size = (2 : Int)) → ((x0_tmp14 = false) → (x0_tmp16 = (32767 : Int)))) →
  (h29 : (x0_size = (2 : Int)) → ((x0_tmp14 = false) → (x0_tmp17 = (decide (x0_payload > x0_tmp16))))) →
  (h30 : (x0_size = (2 : Int)) → ((x0_tmp14 = false) → (x0_tmp18 = x0_tmp17))) →
  (h31 : (x0_size = (2 : Int)) → ((x0_tmp14 = true) → (x0_tmp19 = x0_tmp15))) →
  (h32 : (x0_size = (2 : Int)) → ((x0_tmp14 = false) → (x0_tmp19 = x0_tmp18))) →
  (h33 : (x0_size = (2 : Int)) → (x0_tmp19 = false)) →
  (h34 : (x0_size = (2 : Int)) → (x0_tmp20 = (x0_payload % (65536 : Int)))) →
  (h36 : (x0_size = (2 : Int)) → (x0_tmp21 = x0_tmp20)) →
  (h38 : (x0_size = (4 : Int)) → (x0_tmp22 = (-2147483648 : Int))) →
  (h40 : (x0_size = (4 : Int)) → (x0_tmp23 = (decide (x0_payload < x0_tmp22)))) →
  (h42 : (x0_size = (4 : Int)) → ((x0_tmp23 = true) → (x0_tmp24 = true))) →
  (h43 : (x0_size = (4 : Int)) → ((x0_tmp23 = false) → (x0_tmp25 = (2147483647 : Int)))) →
  (h45 : (x0_size = (4 : Int)) → ((x0_tmp23 = false) → (x0_tmp26 = (decide (x0_payload > x0_tmp25))))) →
  (h46 : (x0_size = (4 : Int)) → ((x0_tmp23 = false) → (x0_tmp27 = x0_tmp26))) →
  (h47 : (x0_size = (4 : Int)) → ((x0_tmp23 = true) → (x0_tmp28 = x0_tmp24))) →
  (h48 : (x0_size = (4 : Int)) → ((x0_tmp23 = false) → (x0_tmp28 = x0_tmp27))) →
  (h49 : (x0_size = (4 : Int)) → (x0_tmp28 = false)) →
  (h50 : (x0_size = (4 : Int)) → (x0_tmp29 = (x0_payload % (4294967296 : Int)))) →
  (h52 : (x0_size = (4 : Int)) → (x0_tmp30 = x0_tmp29)) →
  (h54 : (x0_size = (8 : Int)) → (x0_tmp31 = (x0_payload % (18446744073709551616 : Int)))) →
  (h56 : (x0_size = (1 : Int)) → (x0_tmp32 = x0_tmp12)) →
  (h57 : (x0_size = (2 : Int)) → (x0_tmp32 = x0_tmp21)) →
  (h58 : (x0_size = (4 : Int)) → (x0_tmp32 = x0_tmp30)) →
  (h59 : (x0_size = (8 : Int)) → (x0_tmp32 = x0_tmp31)) →
  (h60 : x0_bits = x0_tmp32) →
  (h65 : match x0_tmp34 with | some b0_result => (((((MakotoPkg.m_coder.sf_wrote x0_original x0_tmp35 x0_start b0_result) ∧ (MakotoPkg.m_coder.sf_word_width x0_size)) ∧ (b0_result = (x0_start + x0_size))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_tmp35 x0_start x0_size) = x0_bits)) ∧ (x0_bits < (MakotoPkg.m_coder.sf_capacity (256 : Int) x0_size))) | none => ((x0_tmp35 = x0_original) ∧ (((¬(MakotoPkg.m_coder.sf_word_width x0_size)) ∨ ((x0_start + x0_size) > (Makoto.Seq.len x0_tmp35))) ∨ (x0_bits ≥ (MakotoPkg.m_coder.sf_capacity (256 : Int) x0_size))))) →
  (h66 : x0_dest = x0_tmp35) →
  (h67 : x0_tmp37 = x0_tmp34) →
  match x0_tmp37 with | some b0_result => ((((MakotoPkg.m_coder.sf_wrote x0_original x0_dest x0_start b0_result) ∧ (MakotoPkg.m_coder.sf_word_width x0_size)) ∧ (b0_result = (x0_start + x0_size))) ∧ ((MakotoPkg.m_coder.sf_signed_word (MakotoPkg.m_coder.sf_le_value x0_dest x0_start x0_size) x0_size) = x0_payload)) | none => ((x0_dest = x0_original) ∧ ((((¬(MakotoPkg.m_coder.sf_word_width x0_size)) ∨ ((x0_start + x0_size) > (Makoto.Seq.len x0_dest))) ∨ (((2 : Int) * x0_payload) < ((0 : Int) - (MakotoPkg.m_coder.sf_capacity (256 : Int) x0_size)))) ∨ (((2 : Int) * x0_payload) ≥ (MakotoPkg.m_coder.sf_capacity (256 : Int) x0_size))))"
claim 0 read "$read_word"
claim 0 write "$write_word"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate raw '/(h6 /s/256 : Int/255 : Int/g' "$read_word"
mutate no_bound '/(h10 /d' "$read_word"
mutate shifted '/(h14 /s/128 :/127 :/' "$read_word"
mutate wrapped '/(h20 /s/65536 :/65535 :/' "$read_word"
mutate width '/(h26 /s/4 : Int/8 : Int/' "$read_word"
mutate missing_long '/(h30 /d' "$read_word"
mutate modulus '/(h32 /s/18446744073709551616/18446744073709551615/' "$read_word"
mutate no_join '/(h35 /d' "$read_word"
mutate endpoint '/(h40 /s/f_next/f_value/' "$read_word"
mutate missing_absent '/(h46 /d' "$read_word"
mutate lost_alias '/(h48 /d' "$read_word"
mutate capture 's/b0_result/x0_start/g' "$read_word"
mutate upper_64 '/(h4 /s/9223372036854775807/9223372036854775808/' "$write_word"
mutate choices '/(h5 /s/8 : Int/7 : Int/' "$write_word"
mutate minimum '/(h6 /s/-128/-129/' "$write_word"
mutate below '/(h8 /s/ < / > /' "$write_word"
mutate high '/(h11 /s/127/128/' "$write_word"
mutate carry '/(h14 /d' "$write_word"
mutate removed_exit '/(h17 /d' "$write_word"
mutate off_by_one '/(h18 /s/256 :/255 :/' "$write_word"
mutate above '/(h29 /s/ > / < /' "$write_word"
mutate false_guard '/(h33 /s/false/true/' "$write_word"
mutate signed_flip '/(h38 /s/-2147483648/2147483648/' "$write_word"
mutate residue '/(h50 /s/%/+/' "$write_word"
mutate truncated '/(h54 /s/18446744073709551616/18446744073709551615/' "$write_word"
mutate lost_join '/(h58 /d' "$write_word"
mutate data '/(h65 /s/x0_bits/x0_payload/g' "$write_word"
mutate changed_result '/^  match /s/x0_payload/x0_bits/g' "$write_word"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model capacity 's/x0_radix \*/x0_radix +/' "$write_word"
bad_model half 's/x0_bits </x0_bits ≤/' "$read_word"
bad_model offset 's/x0_bits -/x0_bits +/' "$write_word"
bad_model width 's/x0_width = (4/x0_width = (3/' "$read_word"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Signed conversions controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 9d9f170bf9ec3347f6771906afd3181a88c40a88465da6a269689c0622df44ed ]
    grep -q '^total 2804 .* restored 2 open 56$' "$tmp/out"
    echo 'Matched the ordered list of 56 open Norito statements.'
fi
