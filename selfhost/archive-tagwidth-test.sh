#!/bin/sh
# Check fixed and compact tag reads, range filtering and the corresponding writes.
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
    "$derive" archive-coverage-v123 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* tagwidth 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
fixed="∀ (x0_data : List Int) (x0_start : Int) (x0_limit : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_test : Bool) (x0_raw : Option MakotoPkg.m_coder.T_Number) (x0_answer : Option MakotoPkg.m_coder.T_Number),
  (h4 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h5 : x0_test = (decide (x0_mode ≠ x0_layout))) →
  (h6 : x0_test = true) →
  (h8 : match x0_raw with | some b0_tag => (((((((x0_start ≤ b0_tag.f_next) ∧ (b0_tag.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_word_width (4 : Int))) ∧ (b0_tag.f_next = (x0_start + (4 : Int)))) ∧ (b0_tag.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int)))) ∧ (b0_tag.f_value < (MakotoPkg.m_coder.sf_capacity (256 : Int) (4 : Int)))) | none => (((¬(MakotoPkg.m_coder.sf_word_width (4 : Int))) ∨ (x0_limit > (Makoto.Seq.len x0_data))) ∨ ((x0_start + (4 : Int)) > x0_limit))) →
  (h9 : x0_answer = x0_raw) →
  match x0_answer with | some b0_tag => (((((x0_start ≤ b0_tag.f_next) ∧ (b0_tag.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (b0_tag.f_value ≤ (4294967295 : Int))) ∧ (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_data x0_start b0_tag.f_next true b0_tag.f_value)) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_tag.f_next = (x0_start + (4 : Int))) ∧ (b0_tag.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int))))))) | none => (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (¬(MakotoPkg.m_coder.sf_has_prefix x0_data x0_start x0_limit true (4294967295 : Int) false))) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((x0_limit > (Makoto.Seq.len x0_data)) ∨ ((x0_start + (4 : Int)) > x0_limit))))"
dense="∀ (x0_data : List Int) (x0_start : Int) (x0_limit : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_test : Bool) (x0_raw : Option MakotoPkg.m_coder.T_Number) (x0_prior : Option MakotoPkg.m_coder.T_Number) (x0_item : MakotoPkg.m_coder.T_Number) (x0_tag : Int) (x0_fits : Bool) (x0_keep : Option MakotoPkg.m_coder.T_Number) (x0_reject : Option MakotoPkg.m_coder.T_Number) (x0_filtered : Option MakotoPkg.m_coder.T_Number) (x0_present : Option MakotoPkg.m_coder.T_Number) (x0_empty : Option MakotoPkg.m_coder.T_Number) (x0_answer : Option MakotoPkg.m_coder.T_Number),
  (h4 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h5 : x0_test = (decide (x0_mode ≠ x0_layout))) →
  (h6 : x0_test = false) →
  (h8 : match x0_raw with | some b0_tag => (((x0_start < b0_tag.f_next) ∧ ((b0_tag.f_next ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_start b0_tag.f_next true b0_tag.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_data x0_start x0_limit true (18446744073709551615 : Int) false))) →
  (h9 : x0_prior = x0_raw) →
  (h11 : ((Option.isSome x0_prior) = true) → (x0_prior = (some x0_item))) →
  (h13 : ((Option.isSome x0_prior) = true) → (x0_tag = x0_item.f_value)) →
  (h15 : ((Option.isSome x0_prior) = true) → (x0_fits = (decide (x0_tag ≤ (4294967295 : Int))))) →
  (h17 : ((Option.isSome x0_prior) = true) → ((x0_fits = true) → (x0_keep = (some x0_item)))) →
  (h19 : ((Option.isSome x0_prior) = true) → ((x0_fits = false) → (x0_reject = (none : Option MakotoPkg.m_coder.T_Number)))) →
  (h21 : ((Option.isSome x0_prior) = true) → ((x0_fits = true) → (x0_filtered = x0_keep))) →
  (h22 : ((Option.isSome x0_prior) = true) → ((x0_fits = false) → (x0_filtered = x0_reject))) →
  (h23 : ((Option.isSome x0_prior) = true) → (x0_present = x0_filtered)) →
  (h25 : ((Option.isSome x0_prior) = false) → (x0_empty = (none : Option MakotoPkg.m_coder.T_Number))) →
  (h27 : ((Option.isSome x0_prior) = true) → (x0_answer = x0_present)) →
  (h28 : ((Option.isSome x0_prior) = false) → (x0_answer = x0_empty)) →
  match x0_answer with | some b0_tag => (((((x0_start ≤ b0_tag.f_next) ∧ (b0_tag.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (b0_tag.f_value ≤ (4294967295 : Int))) ∧ (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_data x0_start b0_tag.f_next true b0_tag.f_value)) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_tag.f_next = (x0_start + (4 : Int))) ∧ (b0_tag.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int))))))) | none => (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (¬(MakotoPkg.m_coder.sf_has_prefix x0_data x0_start x0_limit true (4294967295 : Int) false))) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((x0_limit > (Makoto.Seq.len x0_data)) ∨ ((x0_start + (4 : Int)) > x0_limit))))"
write="∀ (x0_before : List Int) (x0_start : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_tag : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_test : Bool) (x0_compact : Int) (x0_first : Option Int) (x0_small : List Int) (x0_prefix : List Int) (x0_short : Option Int) (x0_smaller : Option Int) (x0_word : Int) (x0_second : Option Int) (x0_large : List Int) (x0_fixed : List Int) (x0_long : Option Int) (x0_larger : Option Int) (x0_after : List Int) (x0_answer : Option Int),
  (h3 : ((0 : Int) ≤ x0_tag) ∧ (x0_tag ≤ (4294967295 : Int))) →
  (h4 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h5 : x0_test = (decide (x0_mode = x0_layout))) →
  (h7 : (x0_test = true) → (x0_compact = x0_tag)) →
  (h12 : (x0_test = true) → (match x0_first with | some b0_end => (((MakotoPkg.m_coder.sf_wrote x0_before x0_small x0_start b0_end) ∧ (b0_end = (x0_start + (if true = true then (MakotoPkg.m_coder.sf_groups x0_compact) else (8 : Int))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_small x0_start b0_end true x0_compact)) | none => ((x0_small = x0_before) ∧ ((x0_start + (if true = true then (MakotoPkg.m_coder.sf_groups x0_compact) else (8 : Int))) > (Makoto.Seq.len x0_small))))) →
  (h13 : (x0_test = true) → (x0_prefix = x0_small)) →
  (h14 : (x0_test = true) → (x0_short = x0_first)) →
  (h15 : (x0_test = true) → (x0_smaller = x0_short)) →
  (h17 : (x0_test = false) → (x0_word = x0_tag)) →
  (h22 : (x0_test = false) → (match x0_second with | some b0_end => (((((MakotoPkg.m_coder.sf_wrote x0_before x0_large x0_start b0_end) ∧ (MakotoPkg.m_coder.sf_word_width (4 : Int))) ∧ (b0_end = (x0_start + (4 : Int)))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_large x0_start (4 : Int)) = x0_word)) ∧ (x0_word < (MakotoPkg.m_coder.sf_capacity (256 : Int) (4 : Int)))) | none => ((x0_large = x0_before) ∧ (((¬(MakotoPkg.m_coder.sf_word_width (4 : Int))) ∨ ((x0_start + (4 : Int)) > (Makoto.Seq.len x0_large))) ∨ (x0_word ≥ (MakotoPkg.m_coder.sf_capacity (256 : Int) (4 : Int))))))) →
  (h23 : (x0_test = false) → (x0_fixed = x0_large)) →
  (h24 : (x0_test = false) → (x0_long = x0_second)) →
  (h25 : (x0_test = false) → (x0_larger = x0_long)) →
  (h27 : (x0_test = true) → (x0_after = x0_prefix)) →
  (h28 : (x0_test = false) → (x0_after = x0_fixed)) →
  (h29 : (x0_test = true) → (x0_answer = x0_smaller)) →
  (h30 : (x0_test = false) → (x0_answer = x0_larger)) →
  match x0_answer with | some b0_end => ((MakotoPkg.m_coder.sf_wrote x0_before x0_after x0_start b0_end) ∧ (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_after x0_start b0_end true x0_tag)) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_end = (x0_start + (4 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_after x0_start (4 : Int)) = x0_tag))))) | none => ((x0_after = x0_before) ∧ ((x0_start + (if x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense then (MakotoPkg.m_coder.sf_groups x0_tag) else (4 : Int))) > (Makoto.Seq.len x0_after)))"
claim 0 fixed "$fixed"
claim 0 dense "$dense"
claim 0 write "$write"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate wrong_layout '/(h4 /s/v_Dense/v_Compact/' "$fixed"
mutate decision '/(h5 /s/≠/=/' "$fixed"
mutate wrong_arm '/(h6 /s/true/false/' "$fixed"
mutate width '/(h8 /s/4 : Int/8 : Int/g' "$fixed"
mutate no_alias '/(h9 /d' "$fixed"
mutate lower_limit '/^  match /s/4294967295/4294967294/g' "$fixed"
mutate permissive '/(h8 /s/18446744073709551615/31/' "$dense"
mutate no_selection '/(h11 /d' "$dense"
mutate wrong_projection '/(h13 /s/f_value/f_next/' "$dense"
mutate boundary '/(h15 /s/ ≤ / < /' "$dense"
mutate missing_some '/(h17 /d' "$dense"
mutate missing_none '/(h19 /d' "$dense"
mutate reversed '/(h21 /s/x0_keep/x0_reject/' "$dense"
mutate rejected '/(h22 /s/x0_reject/x0_keep/' "$dense"
mutate absent '/(h25 /d' "$dense"
mutate wrong_empty '/(h28 /s/x0_empty/x0_present/' "$dense"
mutate excessive '/(h3 /s/4294967295/4294967296/' "$write"
mutate missing_bound '/(h3 /d' "$write"
mutate wrong_guard '/(h5 /s/mode =/mode ≠/' "$write"
mutate input '/(h7 /s/x0_tag/x0_start/' "$write"
mutate shifted '/(h12 /s/x0_start/x0_tag/g' "$write"
mutate word '/(h22 /s/256 : Int/255 : Int/g' "$write"
mutate missing_dest '/(h28 /d' "$write"
mutate other_option '/(h29 /s/x0_smaller/x0_larger/' "$write"
mutate lost_failure '/(h30 /d' "$write"
mutate capture 's/b0_end/x0_start/g' "$write"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model width 's/x0_width = (4/x0_width = (3/' "$fixed"
bad_model capacity 's/x0_radix \*/x0_radix +/' "$write"
bad_model tag_type 's/f_value : Int/f_value : Bool/' "$fixed"
bad_model maximum 's/ ≤ x0_limit/ ≥ x0_limit/' "$dense"
bad_model radix 's/128 : Int/129 : Int/g' "$dense"
bad_model frame 's/b4_i ≥/b4_i </' "$write"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Tag encodings controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5e3a4cc2291f39240e54671415d09757265bde8118f1f0c837fd40b5851aee78 ]
    grep -q '^total 2804 .* tagwidth 3 open 60$' "$tmp/out"
    echo 'Matched the ordered list of 60 open Norito statements.'
fi
