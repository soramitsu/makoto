#!/bin/sh
# Check canonical bounded decoding, updated input, and overlong rejection.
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
    "$derive" archive-coverage-v92 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* decoded 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
word="$mod.T_Number"
vars="∀ (x0_bytes : List Int) (x0_old : List Int) (x0_index : Int) (x0_layout : $ty) (x0_read : Option $word),
  (h1 : x0_layout = $ty.v_Dense) →
  (h2 : ∀ w0 : $word, (x0_read = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →"
count="  (h6 : match x0_read with | some b0_w => (((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_bytes))) ∧ ($mod.sf_prefix x0_bytes (1 : Int) b0_w.f_next (Makoto.toBool (x0_layout ≠ $ty.v_Fixed)) b0_w.f_value)) | none => (¬($mod.sf_has_prefix x0_bytes (1 : Int) (3 : Int) (Makoto.toBool (x0_layout ≠ $ty.v_Fixed)) (18446744073709551615 : Int) false))) →"
tag="  (h6 : match x0_read with | some b0_w => ((((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_bytes))) ∧ (b0_w.f_value ≤ (4294967295 : Int))) ∧ (((x0_layout = $ty.v_Dense) → ($mod.sf_prefix x0_bytes (1 : Int) b0_w.f_next true b0_w.f_value)) ∧ ((¬(x0_layout = $ty.v_Dense)) → ((b0_w.f_next = ((1 : Int) + (4 : Int))) ∧ (b0_w.f_value = ($mod.sf_le_value x0_bytes (1 : Int) (4 : Int))))))) | none => (((x0_layout = $ty.v_Dense) → (¬($mod.sf_has_prefix x0_bytes (1 : Int) (3 : Int) true (4294967295 : Int) false))) ∧ ((¬(x0_layout = $ty.v_Dense)) → (((3 : Int) > (Makoto.Seq.len x0_bytes)) ∨ (((1 : Int) + (4 : Int)) > (3 : Int)))))) →"
data='  (h3 : x0_bytes = ([(99 : Int), (172 : Int), (2 : Int)] : List Int)) →'
some="  x0_read = (some ({ f_value := (300 : Int), f_next := (3 : Int) } : $word))"
none="  x0_read = (none : Option $word)"
good="$vars
$data
$count
$some"
tagged="$vars
$data
$tag
$some"
bad="$vars
  (h3 : x0_bytes = ([(99 : Int), (172 : Int), (0 : Int)] : List Int)) →
$count
$none"
changed="$vars
  (h3 : x0_old = ([(99 : Int), (172 : Int), (2 : Int)] : List Int)) →
  (h4 : x0_index = (2 : Int)) →
  (h5 : x0_bytes = (Makoto.Seq.update x0_old x0_index (128 : Int))) →
$count
$none"
claim 0 count "$good"
claim 0 tag "$tagged"
claim 0 nonminimal "$bad"
claim 0 continuation "$changed"
claim 3 refused_valid "$vars
$data
$count
$none"
mutate() {
    altered=$(printf '%s\n' "$3" | sed "$2")
    [ "$altered" != "$3" ] || exit 1
    claim 3 "$1" "$altered"
}
mutate wrong_start '/(h6 /s/(1 :/(0 :/g' "$good"
mutate truncated '/(h6 /s/(3 :/(2 :/g' "$good"
mutate wrong_value 's/(300 :/(301 :/' "$good"
mutate wrong_next 's/f_next := (3/f_next := (2/' "$good"
mutate scope '/(h2 /d' "$bad"
mutate excess_limit '/(h2 /s/18446744073709551615/18446744073709551616/g' "$changed"
mutate restored '/(h5 /s/128 :/2 :/' "$changed"
mutate unknown_index '/(h4 /d' "$changed"
mutate overrun '/(h4 /s/(2 :/(3 :/' "$changed"
mutate changed_source '/(h3 /s/172 :/171 :/' "$tagged"
mutate different_selector '/(h1 /s/v_Dense/v_Fixed/' "$good"
mutate no_selector '/(h1 /d' "$tagged"
mutate other_width '/(h6 /s/4294967295/4294967296/g' "$tagged"
mutate flipped '/(h6 /s/≠/=/g' "$good"
mutate child '/(h6 /s/false/true/g' "$good"
mutate other_model '/(h6 /s/sf_has_prefix/sf_other/' "$good"
mutate captured 's/b0_w/x0_read/g' "$tagged"
mutate unbounded '/(h3 /s/172 :/256 :/' "$good"
mutate mixed '/(h6 /s/sf_prefix x0_bytes/sf_prefix x0_old/' "$good"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$good"
    defs=$base
}
bad_model more_lengths 's/(11 : Int)/(12 : Int)/'
bad_model alternative_limit 's/≤ x0_limit/< x0_limit/'
bad_model other_shift 's/128 : Int) \* (MakotoPkg.m_coder.sf_low_groups/127 : Int) * (MakotoPkg.m_coder.sf_low_groups/'
bad_model no_child 's/¬(x0_include_child = true)/¬(x0_include_child = false)/'
bad_model swapped_header 's/f_value : Int/f_name : Int/'
bad_model captured_quantifier 's/b4_n/x0_end/g'
bad_model wrong_helper 's/sf_prefix x0_data/sf_alt x0_data/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prefix decoding controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 9b777b25c5a41f6b4ce6404567ba7f36c57574bbbd01b6c3c9d07ca3a6fcb7b6 ]
    grep -q '^total 2804 .* decoded 4 open 125$' "$tmp/out"
    echo 'Matched the ordered list of 125 open Norito statements.'
fi
