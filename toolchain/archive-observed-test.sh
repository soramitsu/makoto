#!/bin/sh
# Check little-endian observations and preservation outside the written region.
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
    "$derive" archive-coverage-v80 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* observed 1 open 0$' "$tmp/out"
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
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →
  ((((x0_count = (some (3 : Int))) ∧ ((Makoto.Seq.get x1_data (0 : Int)) = (16 : Int))) ∧ ((Makoto.Seq.get x1_data (1 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x1_data (2 : Int)) = (128 : Int))) ∧ ((Makoto.Seq.get x1_data (3 : Int)) = (16 : Int))'
claim 0 signed "$signed"
plain='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int) (cr9 : Option MakotoPkg.m_code.T_Number) (x0_decoded : Option MakotoPkg.m_code.T_Number),
  (h1 : x0_number = (65535 : Int)) →
  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →
  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →
  (h4 : match cr8 with | some b0_end => (((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b0_end = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (2 : Int)) = x0_number)) ∧ (x0_number < (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) | none => ((cw8_0 = x0_data) ∧ (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (x0_number ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →
  (h5 : x1_data = cw8_0) →
  (h6 : x0_count = cr8) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →
  ((((Makoto.Seq.get x1_data (0 : Int)) = (16 : Int)) ∧ ((Makoto.Seq.get x1_data (1 : Int)) = (255 : Int))) ∧ ((Makoto.Seq.get x1_data (2 : Int)) = (255 : Int))) ∧ ((Makoto.Seq.get x1_data (4 : Int)) = (16 : Int))'
claim 0 plain "$plain"
wide='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int) (cr9 : Option MakotoPkg.m_code.T_Twin) (x0_decoded : Option MakotoPkg.m_code.T_Twin),
  (h1 : x0_number = (9223372036854775808 : Int)) →
  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →
  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →
  (h4 : match cr8 with | some b0_end => ((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (b0_end = ((1 : Int) + (16 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (8 : Int)) = x0_number)) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 ((1 : Int) + (8 : Int)) (8 : Int)) = (0 : Int))) | none => ((cw8_0 = x0_data) ∧ (((1 : Int) + (16 : Int)) > (Makoto.Seq.len cw8_0)))) →
  (h5 : x1_data = cw8_0) →
  (h6 : x0_count = cr8) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →
  ((((x0_count = (some (17 : Int))) ∧ ((Makoto.Seq.get x1_data (8 : Int)) = (128 : Int))) ∧ ((Makoto.Seq.get x1_data (9 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x1_data (16 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x1_data (17 : Int)) = (16 : Int))'
claim 0 wide "$wide"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
min64=$(printf '%s' "$signed" | sed '/(h1 :/s/-32768/-9223372036854775808/; /(h4 :/s/(2 : Int))/(8 : Int))/g; /(h4 :/s/(2 : Int) b/(8 : Int) b/g; /x0_count = (some /s/some (3 : Int)/some (9 : Int)/; /x0_count = (some /s/x1_data (2 : Int)/x1_data (8 : Int)/; /x0_count = (some /s/x1_data (3 : Int)/x1_data (9 : Int)/')
claim 0 minimum "$min64"
reject signed_wrap "$min64" 's/-9223372036854775808/-9223372036854775809/g'
reject different_sign "$signed" 's/-32768/32768/g'
reject unsigned_wrap "$plain" 's/65535/65536/g'
reject wrong_low "$signed" '/x0_count = (some /s/) = (0 : Int)/) = (1 : Int)/'
reject wrong_high "$signed" '/x0_count = (some /s/128 : Int/127 : Int/'
reject before "$signed" '/x0_count = (some /s/16 : Int/15 : Int/'
reject after "$plain" '/Seq.get x1_data/s/4 : Int/20 : Int/'
reject wrong_half "$wide" '/Seq.get x1_data/s/x1_data (8 : Int)/x1_data (9 : Int)/'
reject wrong_value "$wide" '/Seq.get x1_data/s/128 : Int/1 : Int/'
reject missing_count "$signed" '/(h6 :/d'
reject count_position "$signed" '/Seq.get x1_data/s/some (3 : Int)/some (4 : Int)/'
reject earlier_version "$signed" '/Seq.get x1_data/s/get x1_data/get x0_data/g'
reject stale_data "$wide" '/(h5 :/d'
reject no_domain "$wide" '/(h7 :/d'
reject unknown_write "$plain" '/(h4 :/d'
reject short_extent "$wide" '/(h2 :/s/20 : Nat/16 : Nat/'
reject negative_index "$signed" '/Seq.get x1_data/s/x1_data (0 : Int)/x1_data (-1 : Int)/'
reject unknown_read "$plain" '/Seq.get x1_data/s/get x1_data/get cw8_0/'
reject not_all "$signed" '/Seq.get x1_data/s/∧/∨/'
bad_model() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model next_byte '/@dite/s/x0_at + (1 : Int)/x0_at + (2 : Int)/' "$wide"
bad_model wrong_base '/@dite/s/256 : Int/255 : Int/' "$plain"
bad_model missing_guard '/@dite/s/255 : Int/254 : Int/' "$signed"
bad_model sign_conversion '/if x0_bits/s/32768/32767/g' "$signed"
bad_model incorrect_frame '/x0_before/s/x0_next)/x0_at)/' "$wide"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Byte observation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 257978c988e714ac9716d4a71465d2f8fe990e4a23d94c12c76ca6f6a6af7551 ]
    grep -q '^total 2804 .* observed 4 open 164$' "$tmp/out"
    echo 'Matched the ordered list of 164 open Norito statements.'
fi
