#!/bin/sh
# Check oversized payload rejection and exact input span construction.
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
    "$derive" archive-coverage-v126 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* delimited 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
large="∀ (x0_bytes : List Int) (x0_start : Int) (x0_limit : Int) (x0_compact : Bool) (x0_temp4 : Option MakotoPkg.m_coder.T_Number) (x0_temp5 : Option MakotoPkg.m_coder.T_Number) (x0_header : MakotoPkg.m_coder.T_Number) (x0_temp7 : Int) (x0_temp8 : Int) (x0_temp9 : Int) (x0_temp10 : Int) (x0_temp11 : Bool) (x0_temp12 : Option MakotoPkg.m_coder.T_Span),
  (h5 : match x0_temp4 with | some b0_head => (((x0_start < b0_head.f_next) ∧ ((b0_head.f_next ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes)))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_start b0_head.f_next x0_compact b0_head.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_start x0_limit x0_compact (18446744073709551615 : Int) false))) →
  (h6 : x0_temp5 = x0_temp4) →
  (h8 : x0_temp5 = (some x0_header)) →
  (h10 : x0_temp7 = x0_header.f_value) →
  (h12 : x0_temp8 = x0_header.f_next) →
  (h14 : x0_temp9 = (x0_limit - x0_temp8)) →
  (h16 : x0_temp10 = x0_temp9) →
  (h18 : x0_temp11 = (decide (x0_temp7 > x0_temp10))) →
  (h19 : x0_temp11 = true) →
  (h20 : x0_temp12 = (none : Option MakotoPkg.m_coder.T_Span)) →
  match x0_temp12 with | some b0_part => (((x0_start < b0_part.f_start) ∧ ((b0_part.f_start ≤ b0_part.f_end) ∧ ((b0_part.f_end ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_start b0_part.f_start x0_compact (b0_part.f_end - b0_part.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_start x0_limit x0_compact (18446744073709551615 : Int) true))"
fits="∀ (x0_bytes : List Int) (x0_start : Int) (x0_limit : Int) (x0_compact : Bool) (x0_temp4 : Option MakotoPkg.m_coder.T_Number) (x0_temp5 : Option MakotoPkg.m_coder.T_Number) (x0_header : MakotoPkg.m_coder.T_Number) (x0_temp7 : Int) (x0_temp8 : Int) (x0_temp9 : Int) (x0_temp10 : Int) (x0_temp11 : Bool) (x0_temp12 : Int) (x0_temp13 : Int) (x0_temp14 : Int) (x0_temp15 : Int) (x0_temp16 : Int) (x0_temp17 : MakotoPkg.m_coder.T_Span) (x0_temp18 : Option MakotoPkg.m_coder.T_Span) (x0_temp19 : Option MakotoPkg.m_coder.T_Span) (x0_temp20 : Option MakotoPkg.m_coder.T_Span),
  (h5 : match x0_temp4 with | some b0_head => (((x0_start < b0_head.f_next) ∧ ((b0_head.f_next ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes)))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_start b0_head.f_next x0_compact b0_head.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_start x0_limit x0_compact (18446744073709551615 : Int) false))) →
  (h6 : x0_temp5 = x0_temp4) →
  (h8 : ((Option.isSome x0_temp5) = true) → (x0_temp5 = (some x0_header))) →
  (h10 : ((Option.isSome x0_temp5) = true) → (x0_temp7 = x0_header.f_value)) →
  (h12 : ((Option.isSome x0_temp5) = true) → (x0_temp8 = x0_header.f_next)) →
  (h14 : ((Option.isSome x0_temp5) = true) → (x0_temp9 = (x0_limit - x0_temp8))) →
  (h16 : ((Option.isSome x0_temp5) = true) → (x0_temp10 = x0_temp9)) →
  (h18 : ((Option.isSome x0_temp5) = true) → (x0_temp11 = (decide (x0_temp7 > x0_temp10)))) →
  (h19 : ((Option.isSome x0_temp5) = true) → (x0_temp11 = false)) →
  (h20 : ((Option.isSome x0_temp5) = true) → (x0_temp12 = x0_header.f_next)) →
  (h22 : ((Option.isSome x0_temp5) = true) → (x0_temp13 = x0_header.f_next)) →
  (h24 : ((Option.isSome x0_temp5) = true) → (x0_temp14 = x0_header.f_value)) →
  (h26 : ((Option.isSome x0_temp5) = true) → (x0_temp15 = x0_temp14)) →
  (h28 : ((Option.isSome x0_temp5) = true) → (x0_temp16 = (x0_temp13 + x0_temp15))) →
  (h30 : ((Option.isSome x0_temp5) = true) → (x0_temp17 = ({ f_start := x0_temp12, f_end := x0_temp16 } : MakotoPkg.m_coder.T_Span))) →
  (h32 : ((Option.isSome x0_temp5) = true) → (x0_temp18 = (some x0_temp17))) →
  (h34 : ((Option.isSome x0_temp5) = false) → (x0_temp19 = (none : Option MakotoPkg.m_coder.T_Span))) →
  (h36 : ((Option.isSome x0_temp5) = true) → (x0_temp20 = x0_temp18)) →
  (h37 : ((Option.isSome x0_temp5) = false) → (x0_temp20 = x0_temp19)) →
  match x0_temp20 with | some b0_part => (((x0_start < b0_part.f_start) ∧ ((b0_part.f_start ≤ b0_part.f_end) ∧ ((b0_part.f_end ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_start b0_part.f_start x0_compact (b0_part.f_end - b0_part.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_start x0_limit x0_compact (18446744073709551615 : Int) true))"
claim 0 large "$large"
claim 0 fits "$fits"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate omitted '/(h5 /d' "$large"
mutate wrong_mode '/(h5 /s/x0_compact/true/g' "$large"
mutate no_alias '/(h6 /d' "$large"
mutate no_header '/(h8 /d' "$large"
mutate wrong_size '/(h10 /s/f_value/f_next/' "$large"
mutate wrong_pos '/(h12 /s/f_next/f_value/' "$large"
mutate reversed '/(h14 /s/ - / + /' "$large"
mutate boundary '/(h18 /s/ > / ≥ /' "$large"
mutate successful '/(h19 /s/true/false/' "$large"
mutate missing_answer '/(h20 /d' "$large"
mutate lost_condition '/(h19 /d' "$fits"
mutate earlier '/(h20 /s/f_next/f_value/' "$fits"
mutate offset '/(h22 /s/f_next/f_value/' "$fits"
mutate broken_size '/(h24 /d' "$fits"
mutate truncated '/(h28 /s/ + / - /' "$fits"
mutate field '/(h30 /s/f_end/f_start/' "$fits"
mutate missing_success '/(h32 /d' "$fits"
mutate missing_failure '/(h34 /d' "$fits"
mutate changed_guard '/(h36 /s/true/false/' "$fits"
mutate wrong_policy '/^  match /s/ true/ false/' "$large"
mutate capture 's/b0_part/x0_start/g' "$fits"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model half 's/128 : Int/127 : Int/g' "$large"
bad_model child 's/include_child = true/include_child = false/' "$fits"
bad_model range 's/11 : Int/10 : Int/' "$fits"
bad_model word 's/f_next : Int/f_next : Bool/' "$large"
bad_model shape 's/f_end : Int/f_end : Bool/' "$fits"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Delimited input controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 7d7f8951e75ca3c43ecaa0da1a678ecc653c674c148374c0b0f775d1a404922c ]
    grep -q '^total 2804 .* delimited 2 open 54$' "$tmp/out"
    echo 'Matched the ordered list of 54 open Norito statements.'
fi
