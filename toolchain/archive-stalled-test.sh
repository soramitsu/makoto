#!/bin/sh
# Reject a seal after insufficient space or invalid initial alignment.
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
    "$derive" archive-coverage-v113 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* stalled 1 open 0$' "$tmp/out"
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

def m_coder.sf_effect (x0_prior : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_prior))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_prior b4_i))))

def m_coder.sf_apply (x0_prior : MakotoPkg.m_coder.T_Output) (x0_after : MakotoPkg.m_coder.T_Output) (x0_input : List Int) (x0_out : List Int) (x0_length : Bool) : Prop :=
  (((x0_after.f_layout = x0_prior.f_layout) ∧ (x0_after.f_alignment = x0_prior.f_alignment)) ∧ (x0_after.f_open = x0_prior.f_open)) ∧ (((x0_after.f_failed = true) → (((x0_after.f_pos = x0_prior.f_pos) ∧ ((x0_after.f_compact_length = true) ↔ (x0_prior.f_compact_length = true))) ∧ (x0_out = x0_input))) ∧ ((¬(x0_after.f_failed = true)) → (((¬(x0_prior.f_failed = true)) ∧ (MakotoPkg.m_coder.sf_effect x0_input x0_out x0_prior.f_pos x0_after.f_pos)) ∧ ((x0_after.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_prior.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (x0_length = true)))))))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
writer="$mod.T_Output"
vars="∀ (x0_layout : $ty) (x0_initial : $writer) (x0_middle : $writer) (x0_end : $writer) (x0_input : List Int) (x0_after : List Int) (x0_saved : List Int) (x0_out : List Int) (x0_previous : Option Int) (x0_result : Option Int),
  (h1 : x0_layout = $ty.v_Compact) →
  (h2 : (x0_initial.f_failed = true) ↔ (x0_initial.f_pos = (0 : Int))) →
  (h3 : ((x0_end.f_failed = true) ∨ (x0_end.f_open ≠ (18446744073709551615 : Int))) → (x0_result = (none : Option Int))) →
  (h4 : match x0_result with | some b0_n => ((b0_n = x0_end.f_pos) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_after)))) | none => (x0_after = x0_out)) →"
goal="(x0_result = (none : Option Int)) ∧ (x0_after = x0_saved)"
exhausted="$vars
  (h5 : x0_initial.f_pos = ($mod.sf_offset x0_layout (8 : Int))) →
  (h6 : (¬(x0_middle.f_failed = true)) → (x0_middle.f_pos = (x0_initial.f_pos + (6 : Int)))) →
  (h7 : (x0_end.f_failed = true) ↔ ((x0_middle.f_failed = true) ∨ (x0_middle.f_pos ≥ (Makoto.Seq.len x0_out)))) →
  (h8 : x0_saved = x0_out) →
  (h9 : (Makoto.Seq.len x0_out) = (46 : Int)) →
  $goal"
refused="$vars
  (h5 : x0_initial.f_pos = ($mod.sf_offset x0_layout (5 : Int))) →
  (h6 : (x0_end.f_failed = true) ↔ ((x0_initial.f_failed = true) ∨ (x0_initial.f_pos ≥ (Makoto.Seq.len x0_out)))) →
  (h7 : $mod.sf_apply x0_initial x0_end x0_input x0_out false) →
  (h8 : (x0_previous = (none : Option Int)) ∧ (x0_input = x0_saved)) →
  $goal"
claim 0 exhausted "$exhausted"
claim 0 refused "$refused"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate wrong_width '/(h6 /s/6 : Int/5 : Int/' "$exhausted"
mutate wrong_cap '/(h9 /s/46 : Int/47 : Int/' "$exhausted"
mutate success '/(h7 /s/≥/>/' "$exhausted"
mutate missing_failure '/(h7 /d' "$exhausted"
mutate bad_origin '/(h6 /s/x0_initial.f_pos/x0_end.f_pos/' "$exhausted"
mutate unrelated_table '/(h9 /s/x0_out/x0_input/' "$exhausted"
mutate reversed_guard '/(h6 /s/¬//' "$exhausted"
mutate snapshot '/(h8 /s/x0_out/x0_input/' "$exhausted"
mutate lost_snapshot '/(h8 /d' "$refused"
mutate alignment '/(h5 /s/5 : Int/4 : Int/' "$refused"
mutate wrong_arg '/(h7 /s/x0_input/x0_after/' "$refused"
mutate other_state '/(h7 /s/x0_end/x0_middle/' "$refused"
mutate missing_effect '/(h7 /d' "$refused"
mutate implication '/(h6 /s/↔/→/' "$refused"
mutate prior_condition '/(h2 /d' "$refused"
mutate wrong_table '/(h4 /s/x0_out/x0_input/' "$refused"
mutate captured 's/b0_n/x0_input/g' "$refused"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model success_only 's/x0_after.f_failed = true/x0_after.f_failed = false/' "$refused"
bad_model reflexive 's/x0_out = x0_input/x0_out = x0_out/' "$refused"
bad_model changed_type 's/x0_length : Bool/x0_length : Int/' "$refused"
bad_model repeated_formal 's/x0_input/x0_out/g' "$refused"
bad_model other_writer 's/f_failed : Bool/f_failed : Int/' "$refused"
bad_model changed_frame 's/b4_i ≥/b4_i </' "$refused"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Failed writes controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 0f7ca2575d7654af3885031ee26c788469f5c49c2dcf7df22347abba9cdefe7f ]
    grep -q '^total 2804 .* stalled 2 open 75$' "$tmp/out"
    echo 'Matched the ordered list of 75 open Norito statements.'
fi
