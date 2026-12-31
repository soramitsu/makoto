#!/bin/sh
# The checked read and optional-arm guards force the exact span transition before the new record is constructed.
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
    "$derive" archive-coverage-v129 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* tagread 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_coder.T_TaggedSpan where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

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
tagged="∀ (x0_bytes : List Int) (x0_index : Int) (x0_limit : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_skip : Bool) (x0_invalid : Bool) (x0_bypass : Bool) (x0_alias : Int) (x0_peek : Int) (x0_big : Bool) (x0_test : Bool) (x0_refused : Bool) (x0_at : Int) (x0_value : Int) (x0_absent : Bool) (x0_none : Bool) (x0_done : Bool) (x0_header : Int) (x0_result : Option MakotoPkg.m_coder.T_Span) (x0_inner : Option MakotoPkg.m_coder.T_Span) (x0_span : MakotoPkg.m_coder.T_Span) (x0_start : Int) (x0_finish : Int) (x0_record : MakotoPkg.m_coder.T_TaggedSpan) (x0_yes : Option MakotoPkg.m_coder.T_TaggedSpan) (x0_no : Option MakotoPkg.m_coder.T_TaggedSpan) (x0_answer : Option MakotoPkg.m_coder.T_TaggedSpan),
  (h14 : (x0_invalid = true) → (x0_bypass = true)) →
  (h15 : (x0_invalid = false) → (x0_alias = x0_index)) →
  (h18 : (x0_invalid = false) → (x0_peek = (Makoto.Seq.get x0_bytes x0_alias))) →
  (h20 : (x0_invalid = false) → (x0_big = (decide (x0_peek > (1 : Int))))) →
  (h21 : (x0_invalid = false) → (x0_test = x0_big)) →
  (h22 : (x0_invalid = true) → (x0_refused = x0_bypass)) →
  (h23 : (x0_invalid = false) → (x0_refused = x0_test)) →
  (h24 : x0_refused = false) →
  (h25 : x0_at = x0_index) →
  (h28 : x0_value = (Makoto.Seq.get x0_bytes x0_at)) →
  (h31 : (x0_skip = true) → (x0_absent = (decide (x0_value = (0 : Int))))) →
  (h32 : (x0_skip = true) → (x0_none = x0_absent)) →
  (h34 : (x0_skip = true) → (x0_done = x0_none)) →
  (h36 : x0_done = false) →
  (h37 : x0_header = (x0_index + (1 : Int))) →
  (h40 : match x0_result with | some b0_out => ((((x0_header < b0_out.f_start) ∧ ((b0_out.f_start ≤ b0_out.f_end) ∧ (b0_out.f_end ≤ x0_limit))) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes x0_header b0_out.f_start (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_out.f_end - b0_out.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes x0_header x0_limit (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h41 : x0_inner = x0_result) →
  (h43 : ((Option.isSome x0_inner) = true) → (x0_inner = (some x0_span))) →
  (h45 : ((Option.isSome x0_inner) = true) → (x0_start = x0_span.f_start)) →
  (h47 : ((Option.isSome x0_inner) = true) → (x0_finish = x0_span.f_end)) →
  (h49 : ((Option.isSome x0_inner) = true) → (x0_record = ({ f_tag := x0_value, f_start := x0_start, f_end := x0_finish } : MakotoPkg.m_coder.T_TaggedSpan))) →
  (h51 : ((Option.isSome x0_inner) = true) → (x0_yes = (some x0_record))) →
  (h53 : ((Option.isSome x0_inner) = false) → (x0_no = (none : Option MakotoPkg.m_coder.T_TaggedSpan))) →
  (h55 : ((Option.isSome x0_inner) = true) → (x0_answer = x0_yes)) →
  (h56 : ((Option.isSome x0_inner) = false) → (x0_answer = x0_no)) →
  match x0_answer with | some b0_out => (((((x0_index < b0_out.f_start) ∧ ((b0_out.f_start ≤ b0_out.f_end) ∧ ((b0_out.f_end ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_bytes))))) ∧ (b0_out.f_tag ≤ (1 : Int))) ∧ (b0_out.f_tag = (Makoto.Seq.get x0_bytes x0_index))) ∧ ((((x0_skip = true) ∧ (b0_out.f_tag = (0 : Int))) → ((b0_out.f_start = (x0_index + (1 : Int))) ∧ (b0_out.f_end = b0_out.f_start))) ∧ ((¬((x0_skip = true) ∧ (b0_out.f_tag = (0 : Int)))) → (MakotoPkg.m_coder.sf_prefix x0_bytes (x0_index + (1 : Int)) b0_out.f_start (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_out.f_end - b0_out.f_start))))) | none => ((((x0_limit > (Makoto.Seq.len x0_bytes)) ∨ (x0_index ≥ x0_limit)) ∨ ((Makoto.Seq.get x0_bytes x0_index) > (1 : Int))) ∨ (((¬(x0_skip = true)) ∨ ((Makoto.Seq.get x0_bytes x0_index) ≠ (0 : Int))) ∧ (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes (x0_index + (1 : Int)) x0_limit (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))))"
claim 0 tagged "$tagged"
mutate() {
    changed=$(printf '%s\n' "$tagged" | sed "$2")
    [ "$changed" != "$tagged" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate bypass '/(h14 /d'
mutate wrong_offset '/(h15 /s/x0_index/x0_limit/'
mutate missing_byte '/(h18 /d'
mutate high_tag '/(h20 /s/1 : Int/2 : Int/'
mutate discarded '/(h21 /d'
mutate joined '/(h22 /s/x0_bypass/x0_test/'
mutate unchecked '/(h23 /d'
mutate guard '/(h24 /s/false/true/'
mutate index '/(h25 /d'
mutate tag '/(h28 /s/x0_at/x0_header/'
mutate absent '/(h31 /s/0 : Int/1 : Int/'
mutate predicate '/(h32 /d'
mutate arm '/(h34 /d'
mutate empty '/(h36 /d'
mutate prefix '/(h37 /s/1 : Int/2 : Int/'
mutate layout '/(h40 /s/Fixed/Compact/g'
mutate missing_cases '/(h40 /s/18446744073709551615/255/'
mutate other_alias '/(h41 /d'
mutate missing_span '/(h43 /d'
mutate start '/(h45 /s/f_start/f_end/'
mutate end '/(h47 /d'
mutate wrong_tag '/(h49 /s/x0_value/x0_index/'
mutate failure '/(h53 /d'
mutate success '/(h55 /s/x0_yes/x0_no/'
mutate lost '/(h56 /d'
mutate capture 's/b0_out/x0_record/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$tagged"
    defs=$base
}
bad_schema flag_type 's/f_tag : Int/f_tag : Bool/'
bad_schema wrong_span 's/f_start : Int/f_start : Bool/g'
bad_schema mode 's/Compact/Mode/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Tag decoding controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = ada6b50bf6086d9e0f01dc43b78bbe0009c437c4dc9eac63dda0d372e07e0474 ]
    grep -q '^total 2804 .* tagread 1 open 51$' "$tmp/out"
    echo 'Matched the ordered list of 51 open Norito statements.'
fi
