#!/bin/sh
# Check the selected mode field through a constructor, a state update and an opaque length function.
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
    "$derive" archive-coverage-v142 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* samefield 1 open 0$' "$tmp/out"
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

def m_presets.sf_copy (x0_buf : MakotoPkg.m_presets.T_Config) (x0_src : List Int) (x0_n : Int) : MakotoPkg.m_presets.T_Config :=
  x0_buf

def m_presets.sf_advanced (x0_prev : MakotoPkg.m_presets.T_Config) (x0_data : List Int) (x0_n : Int) : MakotoPkg.m_presets.T_Config :=
  ({ f_algorithm := x0_prev.f_algorithm, f_state := (MakotoPkg.m_presets.sf_copy x0_prev x0_data x0_n).f_state, f_block := (MakotoPkg.m_presets.sf_copy x0_prev x0_data x0_n).f_block, f_low := (x0_prev.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_prev.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_prev.f_low then ((x0_prev.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_prev.f_high } : MakotoPkg.m_presets.T_Config)

def m_presets.sf_push (x0_before : MakotoPkg.m_presets.T_Config) (x0_data : List Int) : MakotoPkg.m_presets.T_Config :=
  MakotoPkg.m_presets.sf_advanced x0_before x0_data (Makoto.Seq.len x0_data)

def m_presets.sf_size (x0_kind : MakotoPkg.m_presets.T_Mode) : Int :=
  match x0_kind with | MakotoPkg.m_presets.T_Mode.v_One => (2 : Int) | MakotoPkg.m_presets.T_Mode.v_Two => (3 : Int)

end MakotoPkg
'
defs=$base
field="∀ (x0_kind : MakotoPkg.m_presets.T_Mode) (x0_bytes : List Int) (x0_start : MakotoPkg.m_presets.T_Config) (x0_alias : MakotoPkg.m_presets.T_Config) (x0_input : MakotoPkg.m_presets.T_Config) (x0_next : MakotoPkg.m_presets.T_Config) (x0_final : MakotoPkg.m_presets.T_Config) (x0_ok : Bool) (x0_written : List Int) (x0_answer : Bool) (x0_output : List Int),
  (h1 : x0_start = (MakotoPkg.m_presets.sf_prepare x0_kind)) →
  (h2 : x0_alias = x0_start) →
  (h3 : x0_input = x0_alias) →
  (h4 : x0_next = (MakotoPkg.m_presets.sf_push x0_input x0_bytes)) →
  (h5 : x0_final = x0_next) →
  (h6 : (x0_ok = true) ↔ ((Makoto.Seq.len x0_written) = (MakotoPkg.m_presets.sf_size x0_final.f_algorithm))) →
  (h7 : x0_output = x0_written) →
  (h8 : x0_answer = x0_ok) →
  (x0_answer = true) ↔ ((Makoto.Seq.len x0_output) = (MakotoPkg.m_presets.sf_size x0_kind))"
claim 0 field "$field"
mutate() {
    changed=$(printf '%s\n' "$field" | sed "$2")
    [ "$changed" != "$field" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate source '/(h1 /s/sf_prepare/sf_missing/'
mutate lost '/(h2 /d'
mutate no_input '/(h3 /d'
mutate step '/(h4 /s/sf_push/sf_other/'
mutate stale '/(h5 /d'
mutate direct '/(h6 /s/↔/→/'
mutate output '/(h7 /d'
mutate result '/(h8 /d'
mutate type 's/x0_alias : MakotoPkg.m_presets.T_Config/x0_alias : Int/'
mutate width '/(h6 /s/sf_size/sf_other/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$field"
    defs=$base
}
bad_schema initial 's/f_algorithm := x0_kind/f_algorithm := MakotoPkg.m_presets.T_Mode.v_One/'
bad_schema modified 's/f_algorithm := x0_prev.f_algorithm/f_algorithm := MakotoPkg.m_presets.T_Mode.v_One/'
bad_schema transform 's/sf_copy x0_prev/sf_other x0_prev/g'
bad_schema short 's/Makoto.Seq.len x0_data/(0 : Int)/'
bad_schema schema 's/f_high : Int/f_high : Bool/'
bad_schema definition 's/x0_kind : MakotoPkg.m_presets.T_Mode) : Int/x0_kind : Int) : Int/'
bad_schema state 's/f_state := match x0_kind/f_state := match x0_other/'
bad_schema alias 's/x0_before/x0_data/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Preserved mode controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d7ca03951e65d9aeee53d7dcbbca5dd5b4bd8192855e2233b38888fbcfa98f42 ]
    grep -q '^total 2804 .* samefield 1 open 24$' "$tmp/out"
    echo 'Matched the ordered list of 24 open Norito statements.'
fi
