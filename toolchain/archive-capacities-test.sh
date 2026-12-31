#!/bin/sh
# Check both out-of-range requests and full output after an unchanged failure.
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
    "$derive" archive-coverage-v93 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* capacities 1 open 0$' "$tmp/out"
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
vars="∀ (x0_initial : List Int) (x0_prior : List Int) (x0_after : List Int) (x0_layout : $ty) (x0_read : Option $word) (x0_refused : Option Int) (x0_written : Option Int),
  (h1 : x0_layout = $ty.v_Compact) →
  (h2 : x0_initial = (List.replicate (4 : Nat) (66 : Int))) →
  (h3 : (Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_initial)) →"
read="  (h4 : match x0_read with | some b0_w => (((((7 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_initial))) ∧ ($mod.sf_prefix x0_initial (7 : Int) b0_w.f_next (Makoto.toBool (x0_layout ≠ $ty.v_Fixed)) b0_w.f_value)) | none => (¬($mod.sf_has_prefix x0_initial (7 : Int) (3 : Int) (Makoto.toBool (x0_layout ≠ $ty.v_Fixed)) (18446744073709551615 : Int) false))) →"
short="  (h5 : match x0_refused with | some b0_n => ((($mod.sf_wrote x0_initial x0_prior (6 : Int) b0_n) ∧ (b0_n = ((6 : Int) + (if x0_layout = $ty.v_Fixed then (8 : Int) else ($mod.sf_groups (1 : Int)))))) ∧ ($mod.sf_prefix x0_prior (6 : Int) b0_n (Makoto.toBool (x0_layout ≠ $ty.v_Fixed)) (1 : Int))) | none => ((x0_prior = x0_initial) ∧ (((6 : Int) + (if x0_layout = $ty.v_Fixed then (8 : Int) else ($mod.sf_groups (1 : Int)))) > (Makoto.Seq.len x0_prior)))) →"
write="  (h6 : (Makoto.Seq.len x0_after) = (Makoto.Seq.len x0_prior)) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →
  (h8 : match x0_written with | some b0_n => ((($mod.sf_wrote x0_prior x0_after (1 : Int) b0_n) ∧ (b0_n = ((1 : Int) + (if x0_layout = $ty.v_Fixed then (8 : Int) else ($mod.sf_groups (300 : Int)))))) ∧ ($mod.sf_prefix x0_after (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ $ty.v_Fixed)) (300 : Int))) | none => ((x0_after = x0_prior) ∧ (((1 : Int) + (if x0_layout = $ty.v_Fixed then (8 : Int) else ($mod.sf_groups (300 : Int)))) > (Makoto.Seq.len x0_after)))) →"
refuse="$vars
$read
$short
  (x0_read = (none : Option $word)) ∧ (x0_refused = (none : Option Int))"
output="$vars
$short
$write
  x0_after = ([(66 : Int), (172 : Int), (2 : Int), (66 : Int)] : List Int)"
claim 0 refused "$refuse"
claim 0 output "$output"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate possible_read '/(h4 /s/(7 :/(1 :/g' "$refuse"
mutate possible_write '/(h5 /s/(6 :/(1 :/g' "$refuse"
mutate unknown_length '/(h3 /d' "$refuse"
mutate unknown_reader '/(h4 /d' "$refuse"
mutate other_result '/(h5 /s/x0_refused/x0_written/g' "$refuse"
mutate in_range '/(h5 /s/(6 :/(0 :/g' "$output"
mutate initial '/(h2 /s/66 :/67 :/' "$output"
mutate prefix '/x0_after = (\[/s/66 :/67 :/' "$output"
mutate suffix '/x0_after = (\[/s/(66 : Int)]/(67 : Int)]/' "$output"
mutate marker '/x0_after = (\[/s/172 :/44 :/' "$output"
mutate digit '/x0_after = (\[/s/(2 :/(3 :/' "$output"
mutate shape '/(h6 /d' "$output"
mutate selection '/(h1 /s/v_Compact/v_Fixed/' "$output"
mutate other_size '/(h8 /s/sf_groups/sf_alt/g' "$output"
mutate overrun '/(h8 /s/(1 :/(3 :/g' "$output"
mutate unbounded '/(h7 /d' "$output"
mutate wrong_buffer '/(h5 /s/x0_prior = x0_initial/x0_prior = x0_after/' "$output"
mutate missing_prior '/(h5 /d' "$output"
mutate shadow 's/b0_n/x0_written/g' "$output"
defs=$(printf '%s\n' "$base" | sed 's/≥ x0_next/> x0_next/')
defs="$defs
"
[ "$defs" != "$base" ] || exit 1
claim 3 changed_write "$output"
claim 3 changed_effect "$refuse"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Writer capacity controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = c0d7bfc01da7caa1437c7073aebff897f5586c01b319b65d3a36a653a5ca03a0 ]
    grep -q '^total 2804 .* capacities 2 open 123$' "$tmp/out"
    echo 'Matched the ordered list of 123 open Norito statements.'
fi
