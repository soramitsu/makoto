#!/bin/sh
# Split an integer table on all constructors, preserving its selected arm.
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
    "$derive" archive-coverage-v43 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* layouts 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Short | v_Long | v_Wide
deriving DecidableEq

def m_sample.sf_width (x0_mode : MakotoPkg.m_sample.T_Mode) : Int :=
  match x0_mode with | MakotoPkg.m_sample.T_Mode.v_Short => (1 : Int) | MakotoPkg.m_sample.T_Mode.v_Long => (3 : Int) | MakotoPkg.m_sample.T_Mode.v_Wide => (5 : Int)

end MakotoPkg
'
defs=$base
table='(match x0_mode with | MakotoPkg.m_sample.T_Mode.v_Short => (1 : Int) | MakotoPkg.m_sample.T_Mode.v_Long => (3 : Int) | MakotoPkg.m_sample.T_Mode.v_Wide => (5 : Int))'
choice='∀ (x0_mode : MakotoPkg.m_sample.T_Mode) (x0_value : Int),
  (h1 : (x0_mode = MakotoPkg.m_sample.T_Mode.v_Short) → (x0_value = (1 : Int))) →
  (h2 : (x0_mode = MakotoPkg.m_sample.T_Mode.v_Long) → (x0_value = (3 : Int))) →
  (h3 : (x0_mode = MakotoPkg.m_sample.T_Mode.v_Wide) → (x0_value = (5 : Int))) →
  x0_value = '
result="∀ (x0_mode : MakotoPkg.m_sample.T_Mode) (x0_value : Int) (x1_stride : Int) (x0_count : Int) (x1_pos : Int) (t0_0 : Option Int),
  (h1 : x0_value = $table) →
  (h2 : x1_stride = x0_value) →
  (h3 : x1_pos = (x0_count * x1_stride)) →
  (h4 : t0_0 = (none : Option Int)) →
  match t0_0 with | some b0_k => False | none => (x1_pos = (x0_count * (MakotoPkg.m_sample.sf_width x0_mode)))"
claim 0 choice "$choice$table"
claim 0 selected "$result"
claim 3 wrong-row "$choice$(printf '%s' "$table" | sed 's/(5 : Int)/(4 : Int)/')"
claim 3 missing-row "$choice$(printf '%s' "$table" | sed 's/ | MakotoPkg.m_sample.T_Mode.v_Wide.*$/)/')"
claim 3 duplicate-row "$choice$(printf '%s' "$table" | sed 's/v_Wide/v_Long/')"
claim 3 extra-row "$choice$(printf '%s' "$table" | sed 's/))$/) | MakotoPkg.m_sample.T_Mode.v_More => (7 : Int))/')"
claim 3 missing-hypothesis "$(printf '%s' "$choice$table" | sed '/(h2 :/d')"
claim 3 unknown-constructor "$choice$(printf '%s' "$table" | sed 's/v_Long/v_Other/')"
claim 3 conditional "$(printf '%s' "$result" | sed 's/h2 : /h2 : (false = true) → /')"
claim 3 broken-alias "$(printf '%s' "$result" | sed 's/x1_stride = x0_value/x1_stride = x0_count/')"
claim 3 different-type "$(printf '%s' "$result" | sed 's/none : Option Int/none : Option Bool/')"
claim 3 no-selection "$(printf '%s' "$result" | sed '/(h4 :/d')"
defs=$(printf '%s' "$base" | sed 's/(5 : Int)/(7 : Int)/')
defs="$defs
"
claim 3 changed-definition "$result"
defs=$(printf '%s' "$base" | sed 's/v_Wide$/v_Wide | v_More/')
defs="$defs
"
claim 3 missing-case "$choice$table"
defs=$(printf '%s' "$base" | sed 's/v_Wide$/v_Long/')
defs="$defs
"
claim 3 duplicate-tag "$choice$table"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Enum lookup controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 6731077cc11750f072be403eed2441d742d40bf9fa8803701e14763e014b49ba ]
    grep -q '^total 2804 .* open 306$' "$tmp/out"
    echo 'Matched the ordered list of 306 open Norito statements.'
fi
