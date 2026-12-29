#!/bin/sh
# Check argument identities, exact full-length wrappers and congruence through the same conditional output contract.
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
    "$derive" archive-coverage-v140 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* forwarding 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_io.T_Format where
  | v_Text | v_Bytes
deriving DecidableEq

structure m_io.T_Buffer where
  f_format : MakotoPkg.m_io.T_Format
  f_bytes : List Int
deriving DecidableEq

def m_io.sf_begin (x0_mode : MakotoPkg.m_io.T_Format) : MakotoPkg.m_io.T_Buffer :=
  ({ f_format := x0_mode, f_bytes := ([] : List Int) } : MakotoPkg.m_io.T_Buffer)

def m_io.sf_append (x0_original : MakotoPkg.m_io.T_Buffer) (x0_more : List Int) (x0_size : Int) : MakotoPkg.m_io.T_Buffer :=
  ({ x0_original with f_bytes := (Makoto.Seq.subrange x0_more (0 : Int) x0_size) })

def m_io.sf_copy (x0_original : MakotoPkg.m_io.T_Buffer) (x0_more : List Int) : MakotoPkg.m_io.T_Buffer :=
  MakotoPkg.m_io.sf_append x0_original x0_more (Makoto.Seq.len x0_more)

def m_io.sf_correct (x0_buffer : MakotoPkg.m_io.T_Buffer) (x0_bytes : List Int) : Prop :=
  x0_buffer.f_bytes = x0_bytes

end MakotoPkg
'
defs=$base
forward="∀ (x0_input : MakotoPkg.m_io.T_Buffer) (x0_bytes : List Int) (x0_length : Int) (x0_ok : Bool) (x0_step : MakotoPkg.m_io.T_Buffer) (x0_out : MakotoPkg.m_io.T_Buffer),
  (h1 : x0_length = (Makoto.Seq.len x0_bytes)) →
  (h2 : (x0_ok = true) ↔ (x0_length ≤ (Makoto.Seq.len x0_bytes))) →
  (h3 : (x0_ok = true) → (x0_step = (MakotoPkg.m_io.sf_append x0_input x0_bytes x0_length))) →
  (h4 : x0_out = x0_step) →
  x0_out = (MakotoPkg.m_io.sf_copy x0_input x0_bytes)"
combined="∀ (x0_kind : MakotoPkg.m_io.T_Format) (x0_bytes : List Int) (x0_initial : MakotoPkg.m_io.T_Buffer) (x0_alias : MakotoPkg.m_io.T_Buffer) (x0_first : MakotoPkg.m_io.T_Buffer) (x0_second : MakotoPkg.m_io.T_Buffer) (x0_final : MakotoPkg.m_io.T_Buffer) (x0_ok : Bool) (x0_written : List Int) (x0_answer : Bool) (x0_output : List Int),
  (h1 : x0_initial = (MakotoPkg.m_io.sf_begin x0_kind)) →
  (h2 : x0_alias = x0_initial) →
  (h3 : x0_first = x0_alias) →
  (h4 : x0_second = (MakotoPkg.m_io.sf_copy x0_first x0_bytes)) →
  (h5 : x0_final = x0_second) →
  (h6 : (x0_ok = true) → (MakotoPkg.m_io.sf_correct x0_final x0_written)) →
  (h7 : x0_output = x0_written) →
  (h8 : x0_answer = x0_ok) →
  (x0_answer = true) → (MakotoPkg.m_io.sf_correct (MakotoPkg.m_io.sf_copy (MakotoPkg.m_io.sf_begin x0_kind) x0_bytes) x0_output)"
claim 0 forward "$forward"
claim 0 combined "$combined"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate no_length "$forward" '/(h1 /d'
mutate forward_only "$forward" '/(h2 /s/↔/→/'
mutate strict "$forward" '/(h2 /s/≤/</'
mutate reverse "$forward" '/(h3 /s/true/false/'
mutate other "$forward" '/(h3 /s/x0_input/x0_out/'
mutate no_step "$forward" '/(h4 /d'
mutate lost "$combined" '/(h1 /d'
mutate missing "$combined" '/(h2 /d'
mutate alias "$combined" '/(h3 /d'
mutate wrong_input "$combined" '/(h4 /s/x0_bytes/x0_written/'
mutate different_call "$combined" '/(h4 /s/sf_copy/sf_other/'
mutate wrong_context "$combined" '/(h5 /s/x0_second/x0_initial/'
mutate guard "$combined" '/(h6 /s/true/false/'
mutate predicate "$combined" '/(h6 /s/sf_correct/sf_other/'
mutate output "$combined" '/(h7 /s/x0_written/x0_bytes/'
mutate stale "$combined" '/(h8 /d'
mutate sort "$combined" 's/x0_alias : MakotoPkg.m_io.T_Buffer/x0_alias : Int/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema length "$forward" 's/Makoto.Seq.len x0_more/Makoto.Seq.len x0_original.f_bytes/'
bad_schema wrong_call "$forward" 's/sf_append x0_original/sf_other x0_original/'
bad_schema duplicate "$forward" 's/x0_more/x0_original/g'
bad_schema type "$forward" 's/x0_size : Int/x0_size : Bool/'
bad_schema predicate "$combined" 's/) : Prop :=/) : Bool :=/'
bad_schema mode "$combined" 's/x0_mode : MakotoPkg.m_io.T_Format/x0_mode : Int/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Argument forwarding controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = af8a933bfc1f71a4647e5cc56efdf2d0af1d2669690d79e65d9cd6e20eef284e ]
    grep -q '^total 2804 .* forwarding 2 open 27$' "$tmp/out"
    echo 'Matched the ordered list of 27 open Norito statements.'
fi
