#!/bin/sh
# Check count and tag observations under both encoding rules.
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
    "$derive" archive-coverage-v91 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* encoded 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
vars="∀ (x0_before : List Int) (x0_after : List Int) (x0_layout : $ty) (x0_written : Option Int),
  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →"
count="  (h4 : match x0_written with | some b0_k => (($mod.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ ($mod.sf_prefix x0_after (1 : Int) b0_k (Makoto.toBool (x0_layout = $ty.v_Dense)) (300 : Int))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = $ty.v_Dense then ($mod.sf_groups (300 : Int)) else (8 : Int))) > (Makoto.Seq.len x0_after)))) →"
tag="  (h4 : match x0_written with | some b0_k => (($mod.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (((x0_layout = $ty.v_Dense) → ($mod.sf_prefix x0_after (1 : Int) b0_k true (300 : Int))) ∧ ((¬(x0_layout = $ty.v_Dense)) → ((b0_k = ((1 : Int) + (4 : Int))) ∧ (($mod.sf_le_value x0_after (1 : Int) (4 : Int)) = (300 : Int)))))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = $ty.v_Dense then ($mod.sf_groups (300 : Int)) else (4 : Int))) > (Makoto.Seq.len x0_after)))) →"
dense="  (h3 : x0_layout = $ty.v_Dense) →"
bytes='  ((x0_written = (some (3 : Int))) ∧ ((Makoto.Seq.get x0_after (1 : Int)) = (172 : Int))) ∧ ((Makoto.Seq.get x0_after (2 : Int)) = (2 : Int))'
fixed="$vars
  (h3 : x0_layout = $ty.v_Compact) →
$count
  (((Makoto.Seq.get x0_after (1 : Int)) = (44 : Int)) ∧ ((Makoto.Seq.get x0_after (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_after (8 : Int)) = (0 : Int))"
short="$vars
$dense
$count
$bytes"
encoded="$vars
$dense
$tag
$bytes"
claim 0 fixed "$fixed"
claim 0 dense "$short"
claim 0 tag "$encoded"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate other_mode '/(h3 /s/v_Compact/v_Dense/' "$fixed"
mutate no_mode '/(h3 /d' "$short"
mutate other_selector '/(h4 /s/v_Dense/v_Fixed/g' "$short"
mutate no_capacity '/(h1 /d' "$encoded"
mutate one_short '/(h1 /s/(9 :/(8 :/' "$fixed"
mutate no_digits '/(h2 /d' "$fixed"
mutate other_prefix '/(h4 /s/sf_prefix/sf_other/' "$encoded"
mutate other_width '/(h4 /s/sf_groups/sf_other/' "$short"
mutate captured 's/b0_k/x0_written/g' "$encoded"
mutate missing_marker 's/(172 :/(44 :/' "$short"
mutate wrong_offset 's/x0_after (1 : Int)) =/x0_after (0 : Int)) =/' "$encoded"
mutate wrong_result 's/some (3 :/some (2 :/' "$short"
mutate overrun 's/(8 : Int)) =/(9 : Int)) =/' "$fixed"
mutate wrong_tag 's/(300 :/(301 :/g' "$encoded"
mutate high_digit 's/(8 : Int)) = (0 :/(8 : Int)) = (1 :/' "$fixed"
mutate retyped '/(h4 /s/true (300/false (300/' "$encoded"
mutate overflow 's/(300 :/(18446744073709551616 :/g' "$short"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model another_variant 's/| v_Dense$/| v_Dense | v_Other/' "$fixed"
bad_model wrong_length '/if g0/s/128 : Int/129 : Int/' "$short"
bad_model marker '/b0_chain/s/(128 : Int) +/(64 : Int) +/' "$encoded"
bad_model radix 's/256 : Int/257 : Int/' "$fixed"
bad_model changed_selector 's/x0_compact = true/x0_compact = false/' "$encoded"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prefix observations controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = badfd391c8009947e05d338dc24eb9d8fe870d1755193e0355b1d005faba32a9 ]
    grep -q '^total 2804 .* encoded 3 open 129$' "$tmp/out"
    echo 'Matched the ordered list of 129 open Norito statements.'
fi
