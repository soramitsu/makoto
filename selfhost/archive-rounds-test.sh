#!/bin/sh
# Check paired signed, unsigned and two-part record contracts.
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
    "$derive" archive-coverage-v79 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* rounds 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_code.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

structure m_code.T_Twin where
  f_low : Int
  f_high : Int
  f_next : Int
deriving DecidableEq

def m_code.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_code.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_code.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_code.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_code.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_signed_word (x0_bits : Int) (x0_width : Int) : Int :=
  if x0_bits < (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int)))) then x0_bits else (x0_bits - ((2 : Int) * (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int))))))

end MakotoPkg
'
defs=$base
signed='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int) (cr9 : Option MakotoPkg.m_code.T_Number) (x0_decoded : Option MakotoPkg.m_code.T_Number),
  (h1 : x0_number = (-32768 : Int)) →
  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →
  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →
  (h4 : match cr8 with | some b0_end => ((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b0_end = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (2 : Int)) (2 : Int)) = x0_number)) | none => ((cw8_0 = x0_data) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (((2 : Int) * x0_number) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int))))) ∨ (((2 : Int) * x0_number) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →
  (h5 : x1_data = cw8_0) →
  (h6 : x0_count = cr8) →
  (h7 : match cr9 with | some b1_record => ((((((1 : Int) ≤ b1_record.f_next) ∧ ((b1_record.f_next ≤ (4 : Int)) ∧ ((4 : Int) ≤ (Makoto.Seq.len x1_data)))) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b1_record.f_next = ((1 : Int) + (2 : Int)))) ∧ (b1_record.f_value = (MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value x1_data (1 : Int) (2 : Int)) (2 : Int)))) | none => (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((4 : Int) > (Makoto.Seq.len x1_data))) ∨ (((1 : Int) + (2 : Int)) > (4 : Int)))) →
  (h8 : x0_decoded = cr9) →
  (x0_count = (some (3 : Int))) ∧ (x0_decoded = (some ({ f_value := (-32768 : Int), f_next := (3 : Int) } : MakotoPkg.m_code.T_Number)))'
claim 0 signed "$signed"
plain='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int) (cr9 : Option MakotoPkg.m_code.T_Number) (x0_decoded : Option MakotoPkg.m_code.T_Number),
  (h1 : x0_number = (65535 : Int)) →
  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →
  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →
  (h4 : match cr8 with | some b0_end => (((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b0_end = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (2 : Int)) = x0_number)) ∧ (x0_number < (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) | none => ((cw8_0 = x0_data) ∧ (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (x0_number ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →
  (h5 : x1_data = cw8_0) →
  (h6 : x0_count = cr8) →
  (h7 : match cr9 with | some b1_record => ((((((((1 : Int) ≤ b1_record.f_next) ∧ (b1_record.f_next ≤ (4 : Int))) ∧ ((4 : Int) ≤ (Makoto.Seq.len x1_data))) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b1_record.f_next = ((1 : Int) + (2 : Int)))) ∧ (b1_record.f_value = (MakotoPkg.m_code.sf_le_value x1_data (1 : Int) (2 : Int)))) ∧ (b1_record.f_value < (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) | none => (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((4 : Int) > (Makoto.Seq.len x1_data))) ∨ (((1 : Int) + (2 : Int)) > (4 : Int)))) →
  (h8 : x0_decoded = cr9) →
  (x0_count = (some (3 : Int))) ∧ (x0_decoded = (some ({ f_value := (65535 : Int), f_next := (3 : Int) } : MakotoPkg.m_code.T_Number)))'
claim 0 plain "$plain"
wide='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int) (cr9 : Option MakotoPkg.m_code.T_Twin) (x0_decoded : Option MakotoPkg.m_code.T_Twin),
  (h1 : x0_number = (9223372036854775808 : Int)) →
  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →
  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →
  (h4 : match cr8 with | some b0_end => ((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (b0_end = ((1 : Int) + (16 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (8 : Int)) = x0_number)) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 ((1 : Int) + (8 : Int)) (8 : Int)) = (0 : Int))) | none => ((cw8_0 = x0_data) ∧ (((1 : Int) + (16 : Int)) > (Makoto.Seq.len cw8_0)))) →
  (h5 : x1_data = cw8_0) →
  (h6 : x0_count = cr8) →
  (h7 : match cr9 with | some b1_record => (((((((1 : Int) ≤ b1_record.f_next) ∧ (b1_record.f_next ≤ (18 : Int))) ∧ ((18 : Int) ≤ (Makoto.Seq.len x1_data))) ∧ (b1_record.f_next = ((1 : Int) + (16 : Int)))) ∧ (b1_record.f_low = (MakotoPkg.m_code.sf_le_value x1_data (1 : Int) (8 : Int)))) ∧ (b1_record.f_high = (MakotoPkg.m_code.sf_le_value x1_data ((1 : Int) + (8 : Int)) (8 : Int)))) | none => (((18 : Int) > (Makoto.Seq.len x1_data)) ∨ (((1 : Int) + (16 : Int)) > (18 : Int)))) →
  (h8 : x0_decoded = cr9) →
  x0_decoded = (some ({ f_low := (9223372036854775808 : Int), f_high := (0 : Int), f_next := (17 : Int) } : MakotoPkg.m_code.T_Twin))'
claim 0 wide "$wide"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
max=$(printf '%s' "$signed" | sed 's/-32768/32767/g')
claim 0 high "$max"
reject too_large "$max" 's/32767/32768/g'
reject too_negative "$signed" 's/-32768/-32769/g'
reject too_wide "$plain" 's/65535/65536/g'
reject not_unsigned "$plain" 's/65535/-1/g'
reject changed_observation "$plain" '/f_value :=/s/65535/65534/'
reject changed_low "$wide" '/f_low :=/s/5808/5807/'
reject changed_high "$wide" '/f_high :=/s/0 : Int/1 : Int/'
reject changed_offset "$signed" '/(h7 :/s/(1 : Int)/(0 : Int)/g'
reject changed_width "$signed" '/(h7 :/s/(2 : Int)/(1 : Int)/g'
reject wrong_stride "$wide" '/(h7 :/s/8 : Int/7 : Int/g'
reject wrong_position "$signed" '/f_next :=/s/3 : Int/2 : Int/g'
reject different_decoder "$plain" '/(h7 :/s/sf_le_value/sf_other/'
reject different_outer "$signed" '/(h7 :/s/sf_signed_word/sf_other/'
reject changed_limit "$wide" '/(h7 :/s/18 : Int/16 : Int/g'
reject short_read "$plain" '/(h2 :/s/20 : Nat/3 : Nat/'
reject short_write "$wide" '/(h2 :/s/20 : Nat/16 : Nat/'
reject missing_value "$signed" '/(h1 :/d'
reject missing_len "$signed" '/(h3 :/d'
reject missing_write "$signed" '/(h4 :/d'
reject missing_alias "$signed" '/(h5 :/d'
reject missing_count "$signed" '/(h6 :/d'
reject missing_read "$signed" '/(h7 :/d'
reject missing_decode "$signed" '/(h8 :/d'
reject wrong_case "$signed" '/(h4 :/s/> (Makoto.Seq.len/< (Makoto.Seq.len/'
reject wrong_guard "$wide" '/(h7 :/s/∨/∧/'
reject wrong_binder "$signed" '/(h7 :/s/b1_record/x0_number/g'
bad_model() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model bad_power '/x0_radix \*/s/ \* / + /' "$signed"
bad_model power_base '/x0_radix \*/s/then (1 : Int)/then (2 : Int)/' "$plain"
bad_model bad_set '/x0_width = (1 : Int)/s/x0_width = (2 : Int)/x0_width = (3 : Int)/' "$signed"
bad_model changed_shape 's/f_value : Int/f_value : Bool/' "$plain"
bad_model different_layout 's/f_high : Int/f_extra : Int/' "$wide"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Word round trip controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 06e51d53aa0b037ca2ddbbdc7bdb1549d65a7a0a066dbc9019508d5422080f07 ]
    grep -q '^total 2804 .* rounds 6 open 168$' "$tmp/out"
    echo 'Matched the ordered list of 168 open Norito statements.'
fi
