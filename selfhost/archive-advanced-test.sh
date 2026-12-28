#!/bin/sh
# Check success and failure updates and conditional compact-length tracking.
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
    "$derive" archive-coverage-v117 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* advanced 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
advance="∀ (x0_prior : MakotoPkg.m_coder.T_Output) (x0_result : Option Int) (x0_length : Bool) (x0_next : Int) (x0_moved : MakotoPkg.m_coder.T_Output) (x0_flag : Bool) (x0_enabled : Bool) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_compact : MakotoPkg.m_coder.T_Layout) (x0_test : Bool) (x0_take : Bool) (x0_skip : Bool) (x0_choice : Bool) (x0_other : Bool) (x0_joined : Bool) (x0_saved : MakotoPkg.m_coder.T_Output) (x0_stopped : MakotoPkg.m_coder.T_Output) (x0_final : MakotoPkg.m_coder.T_Output),
  (h4 : ((Option.isSome x0_result) = true) → (x0_result = (some x0_next))) →
  (h6 : ((Option.isSome x0_result) = true) → (x0_moved = ({ x0_prior with f_pos := x0_next }))) →
  (h8 : ((Option.isSome x0_result) = true) → (x0_flag = x0_moved.f_compact_length)) →
  (h10 : ((Option.isSome x0_result) = true) → ((x0_flag = true) → (x0_enabled = true))) →
  (h11 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → (x0_layout = x0_moved.f_layout))) →
  (h12 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → (x0_compact = MakotoPkg.m_coder.T_Layout.v_Compact))) →
  (h13 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → (x0_test = (decide (x0_layout = x0_compact))))) →
  (h15 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → ((x0_test = true) → (x0_take = x0_length)))) →
  (h16 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → ((x0_test = false) → (x0_skip = false)))) →
  (h17 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → ((x0_test = true) → (x0_choice = x0_take)))) →
  (h18 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → ((x0_test = false) → (x0_choice = x0_skip)))) →
  (h19 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → (x0_other = x0_choice))) →
  (h20 : ((Option.isSome x0_result) = true) → ((x0_flag = true) → (x0_joined = x0_enabled))) →
  (h21 : ((Option.isSome x0_result) = true) → ((x0_flag = false) → (x0_joined = x0_other))) →
  (h22 : ((Option.isSome x0_result) = true) → (x0_saved = ({ x0_moved with f_compact_length := x0_joined }))) →
  (h24 : ((Option.isSome x0_result) = false) → (x0_stopped = ({ x0_prior with f_failed := true }))) →
  (h26 : ((Option.isSome x0_result) = true) → (x0_final = x0_saved)) →
  (h27 : ((Option.isSome x0_result) = false) → (x0_final = x0_stopped)) →
  match x0_result with | some b0_dest => (((x0_final.f_pos = b0_dest) ∧ ((x0_final.f_failed = true) ↔ (x0_prior.f_failed = true))) ∧ ((x0_final.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_final.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (x0_length = true))))) | none => (((x0_final.f_failed = true) ∧ (x0_final.f_pos = x0_prior.f_pos)) ∧ ((x0_final.f_compact_length = true) ↔ (x0_prior.f_compact_length = true)))"
claim 0 advance "$advance"
mutate() {
    changed=$(printf '%s\n' "$advance" | sed "$2")
    [ "$changed" != "$advance" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate wrong_option '/(h4 /s/x0_next/x0_length/'
mutate unlinked '/(h4 /d'
mutate wrong_field '/(h6 /s/f_pos/f_open/'
mutate lost_marker '/(h8 /s/f_compact_length/f_failed/'
mutate old_flag '/(h10 /s/enabled = true/enabled = false/'
mutate layout '/(h12 /s/v_Compact/v_Fixed/'
mutate test '/(h13 /s/x0_layout = x0_compact/x0_layout ≠ x0_compact/'
mutate wrong_flag '/(h15 /s/x0_length/x0_flag/'
mutate other_arm '/(h16 /s/x0_skip = false/x0_skip = true/'
mutate wrong_choice '/(h17 /s/x0_take/x0_skip/'
mutate missing_join '/(h19 /d'
mutate swapped '/(h20 /s/x0_enabled/x0_other/'
mutate first_move '/(h22 /s/x0_moved/x0_prior/'
mutate refused '/(h24 /s/f_failed := true/f_failed := false/'
mutate wrong_output '/(h26 /s/x0_saved/x0_stopped/'
mutate missing_failure '/(h27 /d'
mutate missing_marker '/^  match /s/ ∨ / ∧ /'
mutate captured 's/b0_dest/x0_next/g'
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$advance"
    defs=$base
}
bad_model layout_shape 's/| v_Dense/| v_Unknown/'
bad_model marker_shape 's/f_compact_length : Bool/f_compact_length : Int/'
bad_model position_type 's/f_pos : Int/f_pos : Bool/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Writer transition controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 88cee3e1878beb58d98a0f0dd830b2c439e058f15f79996018d1fbc93e7c6f5c ]
    grep -q '^total 2804 .* advanced 1 open 70$' "$tmp/out"
    echo 'Matched the ordered list of 70 open Norito statements.'
fi
