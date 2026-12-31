#!/bin/sh
# Check relocated nested counts and exact subranges of the enclosing field.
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
    "$derive" archive-coverage-v101 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* nested 1 open 0$' "$tmp/out"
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

structure m_coder.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
span="$mod.T_Region"
vars="∀ (x0_raw : List Int) (x0_prior : List Int) (x0_middle : List Int) (x0_child : List Int) (x0_post : List Int) (x0_layout : $ty) (x0_selector : $ty) (x0_write : Option Int) (x0_patch : Option Int) (x0_a : Option $span) (x0_b : Option $span),
  (h1 : x0_raw = (List.replicate (128 : Nat) (200 : Int))) →
  (h2 : (Makoto.Seq.len x0_post) = (133 : Int)) →
  (h3 : x0_layout = $ty.v_Compact) →
  (h4 : x0_selector = $ty.v_Dense) →
  (h5 : (Makoto.Seq.len x0_middle) = (Makoto.Seq.len x0_post)) →
  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_middle)) → (((0 : Int) ≤ (Makoto.Seq.get x0_middle w0)) ∧ ((Makoto.Seq.get x0_middle w0) ≤ (255 : Int))))) →
  (h8 : x0_child = x0_middle) →
  (h20 : match x0_write with | some b0_n => (($mod.sf_wrote x0_prior x0_middle (2 : Int) b0_n) ∧ ($mod.sf_bytes_after_prefix x0_middle (2 : Int) b0_n (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) x0_raw)) | none => ((x0_middle = x0_prior) ∧ (((2 : Int) + ($mod.sf_field_size (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (Makoto.Seq.len x0_raw))) > (Makoto.Seq.len x0_middle)))) →
  (h30 : match x0_patch with | some b0_n => ((($mod.sf_wrote x0_child x0_post (1 : Int) b0_n) ∧ ((((1 : Int) + (if x0_layout = $mod.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) ≤ (132 : Int)) ∧ ((132 : Int) ≤ (Makoto.Seq.len x0_child)))) ∧ ($mod.sf_bytes_after_prefix x0_post (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (Makoto.Seq.subrange x0_child ((1 : Int) + (if x0_layout = $mod.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) (132 : Int)))) | none => ((x0_post = x0_child) ∧ ((((132 : Int) > (Makoto.Seq.len x0_post)) ∨ (((1 : Int) + (if x0_layout = $mod.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > (132 : Int))) ∨ (((1 : Int) + ($mod.sf_field_size (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (((132 : Int) - (1 : Int)) - (if x0_layout = $mod.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_post))))) →"
byte="$vars
  (((((Makoto.Seq.get x0_post (1 : Int)) = (130 : Int)) ∧ ((Makoto.Seq.get x0_post (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_post (3 : Int)) = (128 : Int))) ∧ ((Makoto.Seq.get x0_post (4 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_post (132 : Int)) = (200 : Int))"
read="$vars
  (h39 : match x0_a with | some b0_s => (((((1 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (133 : Int)))) ∧ ((133 : Int) ≤ (Makoto.Seq.len x0_post))) ∧ ($mod.sf_prefix x0_post (1 : Int) b0_s.f_start (Makoto.toBool (x0_selector ≠ $mod.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬($mod.sf_has_prefix x0_post (1 : Int) (133 : Int) (Makoto.toBool (x0_selector ≠ $mod.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (h45 : match x0_b with | some b0_s => (((((3 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (133 : Int)))) ∧ ((133 : Int) ≤ (Makoto.Seq.len x0_post))) ∧ ($mod.sf_prefix x0_post (3 : Int) b0_s.f_start (Makoto.toBool (x0_selector ≠ $mod.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬($mod.sf_has_prefix x0_post (3 : Int) (133 : Int) (Makoto.toBool (x0_selector ≠ $mod.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →
  (x0_a = (some ({ f_start := (3 : Int), f_end := (133 : Int) } : $span))) ∧ (x0_b = (some ({ f_start := (5 : Int), f_end := (133 : Int) } : $span)))"
claim 0 relocated "$byte"
claim 0 paired "$read"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate start '/(h20 /s/(2 : Int)/(1 : Int)/g' "$read"
mutate different_region '/(h30 /s/(132 : Int)/(133 : Int)/g' "$read"
mutate truncated '/(h2 /s/133 :/132 :/' "$byte"
mutate missing_child '/(h20 /d' "$read"
mutate missing_parent '/(h30 /d' "$read"
mutate changed_child '/(h8 /s/x0_middle/x0_prior/' "$byte"
mutate wrong_form '/(h4 /s/v_Dense/v_Fixed/' "$read"
mutate missing_bytes '/(h7 /d' "$read"
mutate wrong_size '/(h1 /s/128 :/127 :/' "$read"
mutate changed_data '/(h1 /s/200 :/201 :/' "$byte"
mutate parent_digit 's/= (130 :/= (128 :/' "$byte"
mutate child_digit 's/= (128 :/= (130 :/' "$byte"
mutate space_after 's/get x0_post (132/get x0_post (133/' "$byte"
mutate space_before 's/get x0_post (1 :/get x0_post (0 :/' "$byte"
mutate wrong_list '/(h45 /s/x0_post/x0_middle/g' "$read"
mutate wrong_offset '/(h45 /s/(3 : Int)/(2 : Int)/g' "$read"
mutate wrong_start 's/f_start := (5/f_start := (4/' "$read"
mutate wrong_limit '/(h39 /s/(133 :/(132 :/g' "$read"
mutate other_read 's/x0_b = (some/x0_a = (some/' "$read"
mutate captured 's/b0_s/x0_post/g' "$read"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model wrong_subrange 's/subrange x0_data (x0_end/subrange x0_data (x0_at/' "$byte"
bad_model wrong_width 's/128 : Int/129 : Int/g' "$read"
bad_model other_decoder 's/sf_accepts_prefix x0_data/sf_other x0_data/' "$read"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Nested field reads controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 60287ebc0c08b27e04e688293bb2d32c2ac382fa5e1a1f348309dbcab2289842 ]
    grep -q '^total 2804 .* nested 2 open 102$' "$tmp/out"
    echo 'Matched the ordered list of 102 open Norito statements.'
fi
