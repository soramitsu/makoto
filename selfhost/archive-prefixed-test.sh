#!/bin/sh
# Check paired read and write contracts with matching extents and selectors.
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
    "$derive" archive-coverage-v94 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* prefixed 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
word="$mod.T_Number"
vars="∀ (x0_before : List Int) (x0_after : List Int) (x0_data : List Int) (x0_layout : $ty) (x0_selector : $ty) (x0_written : Option Int) (x0_read : Option $word),
  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →"
alias="  (h5 : x0_data = x0_after) →"
count="  (h4 : match x0_written with | some b0_k => (($mod.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ ($mod.sf_prefix x0_after (1 : Int) b0_k (Makoto.toBool (x0_layout = $ty.v_Dense)) (300 : Int))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = $ty.v_Dense then ($mod.sf_groups (300 : Int)) else (8 : Int))) > (Makoto.Seq.len x0_after)))) →"
tag="  (h4 : match x0_written with | some b0_k => (($mod.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (((x0_layout = $ty.v_Dense) → ($mod.sf_prefix x0_after (1 : Int) b0_k true (300 : Int))) ∧ ((¬(x0_layout = $ty.v_Dense)) → ((b0_k = ((1 : Int) + (4 : Int))) ∧ (($mod.sf_le_value x0_after (1 : Int) (4 : Int)) = (300 : Int)))))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = $ty.v_Dense then ($mod.sf_groups (300 : Int)) else (4 : Int))) > (Makoto.Seq.len x0_after)))) →"
read_count="  (h7 : match x0_read with | some b0_w => (((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (9 : Int))) ∧ ((9 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ($mod.sf_prefix x0_data (1 : Int) b0_w.f_next (Makoto.toBool (x0_selector = $ty.v_Dense)) b0_w.f_value)) | none => (¬($mod.sf_has_prefix x0_data (1 : Int) (9 : Int) (Makoto.toBool (x0_selector = $ty.v_Dense)) (18446744073709551615 : Int) false))) →"
read_tag="  (h7 : match x0_read with | some b0_w => ((((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_w.f_value ≤ (4294967295 : Int))) ∧ (((x0_selector = $ty.v_Dense) → ($mod.sf_prefix x0_data (1 : Int) b0_w.f_next true b0_w.f_value)) ∧ ((¬(x0_selector = $ty.v_Dense)) → ((b0_w.f_next = ((1 : Int) + (4 : Int))) ∧ (b0_w.f_value = ($mod.sf_le_value x0_data (1 : Int) (4 : Int))))))) | none => (((x0_selector = $ty.v_Dense) → (¬($mod.sf_has_prefix x0_data (1 : Int) (3 : Int) true (4294967295 : Int) false))) ∧ ((¬(x0_selector = $ty.v_Dense)) → (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (((1 : Int) + (4 : Int)) > (3 : Int)))))) →"
fixed="$vars
  (h3 : x0_layout = $ty.v_Compact) →
$count
$alias
  (h6 : x0_selector = $ty.v_Compact) →
$read_count
  (x0_written = (some (9 : Int))) ∧ (x0_read = (some ({ f_value := (300 : Int), f_next := (9 : Int) } : $word)))"
dense="$vars
  (h3 : x0_layout = $ty.v_Dense) →
$tag
$alias
  (h6 : x0_selector = $ty.v_Dense) →
$read_tag
  x0_read = (some ({ f_value := (300 : Int), f_next := (3 : Int) } : $word))"
claim 0 fixed "$fixed"
claim 0 dense "$dense"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate one_short '/(h1 /s/9 :/8 :/' "$fixed"
mutate untyped '/(h2 /d' "$fixed"
mutate wrong_mode '/(h3 /s/v_Compact/v_Dense/' "$fixed"
mutate wrong_reader '/(h6 /s/v_Dense/v_Fixed/' "$dense"
mutate isolated '/(h5 /d' "$fixed"
mutate unknown_width '/(h7 /s/sf_has_prefix/sf_alt/' "$fixed"
mutate changed_write '/(h4 /s/300 :/301 :/g' "$dense"
mutate changed_read '/f_value :=/s/300 :/301 :/' "$dense"
mutate width '/(h7 /s/(9 :/(8 :/g' "$fixed"
mutate same_old '/(h5 /s/x0_after/x0_before/' "$dense"
mutate other_relation '/(h7 /s/sf_prefix/sf_other/' "$dense"
mutate other_offset '/(h4 /s/(1 :/(0 :/g' "$fixed"
mutate written '/x0_written = (some/s/(9 :/(8 :/' "$fixed"
mutate missed_limit '/(h7 /s/4294967295/4294967294/g' "$dense"
mutate malformed '/(h4 /s/some b0_k/some x0_read/' "$dense"
mutate capture 's/b0_w/x0_data/g' "$fixed"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model length 's/(11 : Int)/(10 : Int)/' "$fixed"
bad_model condition 's/≤ x0_limit/< x0_limit/' "$dense"
bad_model variable '/b0_chain/s/(128 : Int) +/(64 : Int) +/' "$dense"
bad_model fixed_digit 's/256 : Int/257 : Int/' "$fixed"
bad_model record 's/f_next : Int/f_pos : Int/' "$fixed"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prefix round trips controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8bca5717c88be00cead7871769e200eea326aafb877c84fcc2c471f96f3c3c27 ]
    grep -q '^total 2804 .* prefixed 2 open 121$' "$tmp/out"
    echo 'Matched the ordered list of 121 open Norito statements.'
fi
