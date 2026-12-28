#!/bin/sh
# Validate each selected list, all initial fields and the exact range conclusion before accepting a preset constructor.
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
    "$derive" archive-coverage-v141 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* presets 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_presets.T_Mode where
  | v_One | v_Two
deriving DecidableEq

structure m_presets.T_Config where
  f_algorithm : MakotoPkg.m_presets.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_presets.sf_prepare (x0_kind : MakotoPkg.m_presets.T_Mode) : MakotoPkg.m_presets.T_Config :=
  ({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config)

end MakotoPkg
'
defs=$base
call="∀ (x0_tag : MakotoPkg.m_presets.T_Mode) (x0_a : List Int) (x0_b : List Int) (x0_chosen : List Int) (x0_state : List Int) (x0_empty : List Int) (x0_out : MakotoPkg.m_presets.T_Config),
  (h1 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_One) → (x0_a = ([(0 : Int), (18446744073709551615 : Int)] : List Int))) →
  (h2 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_Two) → (x0_b = ([(15 : Int), (7 : Int)] : List Int))) →
  (h3 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_One) → (x0_chosen = x0_a)) →
  (h4 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_Two) → (x0_chosen = x0_b)) →
  (h5 : x0_state = x0_chosen) →
  (h6 : x0_empty = (List.replicate (3 : Nat) (0 : Int))) →
  (h7 : x0_out = ({ f_algorithm := x0_tag, f_state := x0_state, f_block := x0_empty, f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config)) →
  x0_out = (MakotoPkg.m_presets.sf_prepare x0_tag)"
claim 0 call "$call"
range="∀ (x0_kind : MakotoPkg.m_presets.T_Mode),
  (((Makoto.Seq.len (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_state)) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_state) w0)) ∧ ((Makoto.Seq.get (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_state) w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_block)) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_block) w0)) ∧ ((Makoto.Seq.get (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_block) w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_low)) ∧ ((({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_low) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_high)) ∧ ((({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_presets.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config).f_high) ≤ (18446744073709551615 : Int)))))"
claim 0 range "$range"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate value "$call" '/(h1 /s/18446744073709551615/18446744073709551614/'
mutate missing "$call" '/(h2 /d'
mutate crossed "$call" '/(h3 /s/x0_a/x0_b/'
mutate duplicate "$call" '/(h4 /s/v_Two/v_One/'
mutate lost "$call" '/(h5 /d'
mutate extra "$call" '/(h6 /s/3 : Nat/4 : Nat/'
mutate block "$call" '/(h6 /s/0 : Int/1 : Int/'
mutate selected "$call" '/(h7 /s/f_state := x0_state/f_state := x0_a/'
mutate counters "$call" '/(h7 /s/0 : Int/1 : Int/'
mutate negative "$range" 's/(15 : Int)/(-1 : Int)/g'
mutate overflow "$range" 's/18446744073709551615/18446744073709551616/g'
mutate unequal "$range" 's/, (7 : Int)//g'
mutate length "$range" 's/2 : Int/1 : Int/'
mutate wrong_field "$range" 's/\.f_state/.f_block/'
mutate narrower "$range" 's/≤ (18446744073709551615/≤ (255/'
mutate count "$range" 's/3 : Nat/4 : Nat/g'
mutate changed_one "$range" 's/(7 : Int)/(8 : Int)/'
mutate altered "$range" 's/0 : Int), f_low/256 : Int), f_low/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$call"
    defs=$base
}
bad_schema extra '/^  |/s/v_Two/v_Two | v_Three/'
bad_schema duplicate '/^  |/s/v_Two/v_One/'
bad_schema type 's/f_high : Int/f_high : Bool/'
bad_schema content 's/(7 : Int)/(9 : Int)/'
bad_schema truncation 's/(3 : Nat)/(1 : Nat)/'
bad_schema anonymous 's/match x0_kind/match x0_other/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Literal presets controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d3d6ec406812b6240660992ba7033de9f55a2454a09eb4a8d2bebb016c390de4 ]
    grep -q '^total 2804 .* presets 2 open 25$' "$tmp/out"
    echo 'Matched the ordered list of 25 open Norito statements.'
fi
