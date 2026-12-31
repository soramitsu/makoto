#!/bin/sh
# Check the failure boundary and successful position through a writer update.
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
    "$derive" archive-coverage-v118 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* reserved 1 open 0$' "$tmp/out"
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
vars="∀ (x0_prior : MakotoPkg.m_coder.T_Output) (x0_error : Bool) (x0_live : Bool) (x0_start : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_raw : Option Int) (x0_buffer : List Int) (x0_dest : List Int) (x0_token : Option Int) (x0_result : Option Int) (x0_moved : MakotoPkg.m_coder.T_Output) (x0_staged : MakotoPkg.m_coder.T_Output) (x0_position : Int) (x0_opened : MakotoPkg.m_coder.T_Output) (x0_after : MakotoPkg.m_coder.T_Output) (x0_final : List Int),
  (h9 : x0_error = x0_prior.f_failed) →
  (h10 : x0_live = (!x0_error)) →
  (h12 : (x0_live = true) → (x0_start = x0_prior.f_pos)) →
  (h14 : (x0_live = true) → (x0_layout = x0_prior.f_layout)) →
  (h19 : (x0_live = true) → (match x0_raw with | some b0_pos => (((x0_start < b0_pos) ∧ (b0_pos ≤ (Makoto.Seq.len x0_buffer))) ∧ (b0_pos = (x0_start + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) | none => ((x0_start + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > (Makoto.Seq.len x0_buffer)))) →
  (h20 : (x0_live = true) → (x0_dest = x0_buffer)) →
  (h21 : (x0_live = true) → (x0_token = x0_raw)) →
  (h22 : (x0_live = true) → (x0_result = x0_token)) →
  (h26 : (x0_live = true) → (match x0_result with | some b0_pos => (((x0_moved.f_pos = b0_pos) ∧ ((x0_moved.f_failed = true) ↔ (x0_prior.f_failed = true))) ∧ ((x0_moved.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_moved.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (true = true))))) | none => (((x0_moved.f_failed = true) ∧ (x0_moved.f_pos = x0_prior.f_pos)) ∧ ((x0_moved.f_compact_length = true) ↔ (x0_prior.f_compact_length = true))))) →
  (h27 : (x0_live = true) → (x0_staged = x0_moved)) →
  (h30 : (x0_live = true) → (x0_opened = ({ x0_staged with f_open := x0_position }))) →
  (h32 : (x0_live = true) → (x0_after = x0_opened)) →
  (h33 : (x0_live = false) → (x0_after = x0_prior)) →
  (h34 : (x0_live = true) → (x0_final = x0_dest)) →"
reject="$vars
  (¬(x0_prior.f_failed = true)) → ((x0_after.f_failed = true) ↔ ((x0_prior.f_pos + (if x0_prior.f_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > (Makoto.Seq.len x0_final)))"
advance="$vars
  (¬(x0_after.f_failed = true)) → (x0_after.f_pos = (x0_prior.f_pos + (if x0_prior.f_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))"
claim 0 reject "$reject"
claim 0 advance "$advance"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate lost_negation '/(h10 /s/!//' "$reject"
mutate wrong_start '/(h12 /s/f_pos/f_open/' "$advance"
mutate no_layout '/(h14 /d' "$advance"
mutate short_width '/(h19 /s/8 : Int/4 : Int/g' "$reject"
mutate boundary '/(h19 /s/ > / ≥ /' "$reject"
mutate wrong_comparison '/(h19 /s/ ≤ / < /' "$advance"
mutate omitted_output '/(h20 /d' "$reject"
mutate unlinked '/(h21 /d' "$reject"
mutate substituted '/(h22 /s/x0_token/x0_result/' "$advance"
mutate failed '/(h26 /s/failed = true/failed = false/' "$reject"
mutate wrong_state '/(h27 /s/x0_moved/x0_prior/' "$advance"
mutate lost_position '/(h30 /s/f_open/f_pos/' "$advance"
mutate wrong_success '/(h32 /s/x0_opened/x0_prior/' "$advance"
mutate missing_failure '/(h33 /d' "$advance"
mutate lost_alias '/(h34 /d' "$reject"
mutate other_guard '/(h26 /s/x0_live = true/x0_live = false/' "$reject"
mutate wrong_conclusion '/^  (¬/s/8 : Int/7 : Int/' "$advance"
mutate captured 's/b0_pos/x0_start/g' "$reject"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$advance"
    defs=$base
}
bad_model missing_layout 's/| v_Dense/| v_New/'
bad_model other_state 's/f_failed : Bool/f_failed : Int/'
bad_model position_type 's/f_pos : Int/f_pos : Bool/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Field reservations controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 2841ccab20d239b6bcd979f80aed8f79edd813060d1802fa2b6e821c12f58e3b ]
    grep -q '^total 2804 .* reserved 2 open 68$' "$tmp/out"
    echo 'Matched the ordered list of 68 open Norito statements.'
fi
