#!/bin/sh
# Validate short buffer preservation and exact text output across the complete destination.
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
    "$derive" archive-coverage-v115 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* fitted 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_string.T_Store where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

def m_string.sf_clear : MakotoPkg.m_string.T_Store :=
  ({ f_bytes := List.replicate (65535 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_string.T_Store)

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
mod=MakotoPkg.m_string
ty="$mod.T_Store"
vars="∀ (x0_initial : $ty) (x0_first : $ty) (x0_final : $ty) (x0_old : Int) (x0_new : Int) (x0_good : List Int) (x0_bad : List Int) (x0_yes : Bool) (x0_no : Bool) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_in : List Int) (x0_dest : List Int) (x0_n : Option Int),
  (h1 : x0_initial = $mod.sf_clear) →
  (h2 : x0_old = x0_initial.f_used) →
  (h3 : x0_new = x0_final.f_used) →
  (h4 : x0_bad = ([(192 : Int), (130 : Int)] : List Int)) →"
steps="  (h5 : ((Makoto.Seq.len x0_good) = (2 : Int)) → ((x0_yes = true) ↔ ((((Makoto.Seq.get x0_good (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_good (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_good (0 : Int))) ∧ ((Makoto.Seq.get x0_good (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_good (1 : Int))) ∧ ((Makoto.Seq.get x0_good (1 : Int)) ≤ (191 : Int))))))) →
  (h6 : ((x0_yes = true) → (((x0_first.f_used = (Makoto.Seq.len x0_good)) ∧ (x0_first.f_used ≤ (Makoto.Seq.len x0_first.f_bytes))) ∧ ((Makoto.Seq.subrange x0_first.f_bytes (0 : Int) x0_first.f_used) = x0_good))) ∧ ((¬(x0_yes = true)) → (x0_first = x0_initial))) →
  (h7 : ((Makoto.Seq.len x0_bad) = (2 : Int)) → ((x0_no = true) ↔ ((((Makoto.Seq.get x0_bad (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_bad (0 : Int))) ∧ ((Makoto.Seq.get x0_bad (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_bad (1 : Int))) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) ≤ (191 : Int))))))) →
  (h8 : ((x0_no = true) → (((x0_final.f_used = (Makoto.Seq.len x0_bad)) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ ((Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used) = x0_bad))) ∧ ((¬(x0_no = true)) → (x0_final = x0_first))) →
  (h9 : x0_good ="
write="$vars
$steps ([(206 : Int), (169 : Int)] : List Int)) →
  (h10 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →
  (h11 : x0_in = (List.replicate (6 : Nat) (11 : Int))) →
  (h12 : (Makoto.Seq.len x0_dest) = (Makoto.Seq.len x0_in)) →
  (h13 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dest w0)) ∧ ((Makoto.Seq.get x0_dest w0) ≤ (255 : Int))))) →
  (h14 : match x0_n with | some b0_end => ((((((((2 : Int) < b0_end) ∧ (b0_end ≤ (Makoto.Seq.len x0_dest))) ∧ (x0_final.f_used < (b0_end - (2 : Int)))) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ (MakotoPkg.m_coder.sf_wrote x0_in x0_dest (2 : Int) b0_end)) ∧ (MakotoPkg.m_coder.sf_prefix x0_dest (2 : Int) (b0_end - x0_final.f_used) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_final.f_used)) ∧ ((Makoto.Seq.subrange x0_dest (b0_end - x0_final.f_used) b0_end) = (Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used))) | none => ((x0_dest = x0_in) ∧ ((x0_final.f_used > (Makoto.Seq.len x0_final.f_bytes)) ∨ ((((2 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups x0_final.f_used))) + x0_final.f_used) > (Makoto.Seq.len x0_dest))))) →"
good="$write
  (x0_n = (some (5 : Int))) ∧ (x0_dest = ([(11 : Int), (11 : Int), (2 : Int), (206 : Int), (169 : Int), (11 : Int)] : List Int))"
small=$(printf '%s\n' "$write" | sed '/(h14 /s/2 : Int/4 : Int/g')
short="$small
  (x0_n = (none : Option Int)) ∧ (x0_dest = (List.replicate (6 : Nat) (11 : Int)))"
claim 0 good "$good"
claim 0 short "$short"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate spare '/(h14 /s/4 : Int/3 : Int/g' "$short"
mutate snapshot '/(h14 /s/x0_dest = x0_in/x0_dest = x0_dest/' "$short"
mutate unknown_bounds '/(h12 /d' "$short"
mutate bad_copy '/^  (x0_n /s/11 : Int/22 : Int/' "$short"
mutate bad_extent '/^  (x0_n /s/6 : Nat/5 : Nat/' "$short"
mutate allow_zero '/(h14 /s/f_used </f_used ≤/' "$short"
mutate first '/^  (x0_n /s/11 : Int/8 : Int/' "$good"
mutate suffix '/^  (x0_n /s/11 : Int)]/88 : Int)]/' "$good"
mutate header '/^  (x0_n /s/2 : Int/3 : Int/' "$good"
mutate data '/^  (x0_n /s/206 : Int/205 : Int/' "$good"
mutate endpoint '/^  (x0_n /s/5 : Int/4 : Int/' "$good"
mutate other_source '/(h14 /s/x0_final.f_bytes/x0_initial.f_bytes/g' "$good"
mutate invalid_source '/(h9 /s/169 : Int/192 : Int/' "$good"
mutate valid_store '/(h4 /s/192 :/194 :/' "$good"
mutate fixed '/(h10 /s/v_Dense/v_Fixed/' "$good"
mutate unsupported '/(h13 /d' "$good"
mutate capture 's/b0_end/x0_new/g' "$good"
mutate undeclared '/(h14 /s/sf_groups/sf_other/' "$good"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model layout 's/| v_Dense/| v_Changed/' "$good"
bad_model radix 's/128 : Int/129 : Int/' "$good"
bad_model changed_frame 's/b4_i ≥/b4_i </' "$good"
bad_model missing_field '/f_bytes : List Int/d' "$short"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Owned text output controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 4727ea2534bf85cf2cdafd1faf1d9ce319e225a1596e46377b4518cc0335c4cf ]
    grep -q '^total 2804 .* fitted 2 open 72$' "$tmp/out"
    echo 'Matched the ordered list of 72 open Norito statements.'
fi
