#!/bin/sh
# Check failed seal attempts for directly open fields and nested closing operations.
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
    "$derive" archive-coverage-v112 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* interrupted 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Node where
  f_at : Int
  f_parent : Int
deriving DecidableEq

structure m_coder.T_Output where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_alignment : Int
  f_pos : Int
  f_failed : Bool
  f_compact_length : Bool
  f_open : Int
deriving DecidableEq

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
writer="$mod.T_Output"
mark="$mod.T_Node"
vars="∀ (x0_layout : $ty) (x0_initial : $writer) (x0_begun : $writer) (x0_nested : $writer) (x0_state : $writer) (x0_token : $mark) (x0_parent : $mark) (x0_before : List Int) (x0_after : List Int) (x0_saved : List Int) (x0_result : Option Int),
  (h1 : x0_layout = $ty.v_Fixed) →
  (h2 : x0_initial.f_pos = ($mod.sf_offset x0_layout (16 : Int))) →
  (h3 : (x0_initial.f_failed = true) ↔ (x0_initial.f_pos = (0 : Int))) →
  (h4 : (x0_token.f_at = x0_initial.f_pos) ∧ (x0_token.f_parent = x0_initial.f_open)) →
  (h5 : (¬(x0_initial.f_failed = true)) → (x0_begun.f_open = x0_token.f_at)) →
  (h6 : x0_saved = x0_before) →
  (h7 : ((x0_state.f_failed = true) ∨ (x0_state.f_open ≠ (18446744073709551615 : Int))) → (x0_result = (none : Option Int))) →
  (h8 : match x0_result with | some b0_n => ((b0_n = x0_state.f_pos) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_after)))) | none => (x0_after = x0_before)) →"
goal="(x0_result = (none : Option Int)) ∧ (x0_after = x0_saved)"
opened="$vars
  (h9 : x0_state = x0_begun) →
  $goal"
inner="$vars
  (h9 : x0_state = x0_nested) →
  (h10 : (x0_parent.f_at = x0_begun.f_pos) ∧ (x0_parent.f_parent = x0_begun.f_open)) →
  (h11 : (¬(x0_nested.f_failed = true)) → (x0_nested.f_open = x0_parent.f_parent)) →
  $goal"
claim 0 opened "$opened"
claim 0 inner "$inner"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate invalid_alignment '/(h2 /s/16 :/3 :/' "$opened"
mutate missing_start '/(h2 /d' "$inner"
mutate reversed_guard '/(h5 /s/¬//' "$opened"
mutate other_guard '/(h3 /s/x0_initial.f_pos/x0_begun.f_pos/' "$inner"
mutate parent_position '/(h4 /s/x0_initial.f_pos/x0_initial.f_open/' "$inner"
mutate later_sentinel '/(h7 /s/18446744073709551615/48/' "$opened"
mutate unopened '/(h9 /s/x0_begun/x0_initial/' "$opened"
mutate unknown_layout '/(h1 /d' "$inner"
mutate missing_arm '/(h8 /d' "$opened"
mutate wrong_snapshot '/(h6 /d' "$inner"
mutate other_origin '/(h10 /s/x0_begun/x0_initial/g' "$inner"
mutate parent_lost '/(h11 /s/f_parent/f_at/' "$inner"
mutate wrong_guard '/(h11 /s/x0_nested.f_failed/x0_initial.f_failed/' "$inner"
mutate captured 's/b0_n/x0_initial/g' "$opened"
mutate invalid_fallback '/(h8 /s/x0_after = x0_before/x0_before = x0_before/' "$opened"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model unknown_guard 's/64 : Nat/32 : Nat/' "$inner"
bad_model other_mark 's/f_at : Int/f_at : Bool/' "$opened"
bad_model other_state 's/f_failed : Bool/f_failed : Int/' "$opened"
bad_model missing_field '/f_parent : Int/d' "$inner"
bad_model changed_default 's/then (48 : Int)/then (0 : Int)/' "$opened"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Open field protection controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8016e8370720ccf5fe27b6705922ea69ea7cc8dfe496aa5adb3db8c2b9c3eca3 ]
    grep -q '^total 2804 .* interrupted 2 open 77$' "$tmp/out"
    echo 'Matched the ordered list of 77 open Norito statements.'
fi
