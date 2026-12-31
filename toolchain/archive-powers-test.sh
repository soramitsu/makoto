#!/bin/sh
# Positive integral powers require the complete recurrence and both domain bounds.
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
    "$derive" archive-coverage-v30 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* powers 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_factor (x0_base : Int) (x0_count : Int) : Int :=
  if g0 : (x0_base > (0 : Int)) ∧ (x0_count ≥ (0 : Int)) then (if c1 : x0_count = (0 : Int) then (1 : Int) else (x0_base * (MakotoPkg.m_sample.sf_factor x0_base (x0_count - (1 : Int))))) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
direct='∀ (x0_scale : Int) (x0_n : Int) (x0_value : Int),
  (h1 : x0_scale > (0 : Int)) →
  (h2 : x0_n > (0 : Int)) →
  '
step='(MakotoPkg.m_sample.sf_factor x0_scale x0_n) = (x0_scale * (MakotoPkg.m_sample.sf_factor x0_scale (x0_n - (1 : Int))))'
divide='((x0_value / x0_scale) / (MakotoPkg.m_sample.sf_factor x0_scale (x0_n - (1 : Int)))) = (x0_value / (MakotoPkg.m_sample.sf_factor x0_scale x0_n))'
positive='(MakotoPkg.m_sample.sf_factor x0_scale (x0_n - (1 : Int))) > (0 : Int)'
claim 0 step "$direct$step"
claim 0 divide "$direct$divide"
claim 0 positive "$direct$positive"
claim 3 insufficient-base "$(printf '%s' "$direct$step" | sed 's/h1 : x0_scale >/h1 : x0_scale ≥/')"
claim 3 insufficient-steps "$(printf '%s' "$direct$positive" | sed 's/h2 : x0_n >/h2 : x0_n ≥/')"
claim 3 guarded "$(printf '%s' "$direct$divide" | sed 's/h1 : /h1 : False → /')"
claim 3 wrong-dividend "$(printf '%s' "$direct$divide" | sed 's/ = (x0_value/ = (x0_scale/')"
claim 3 wrong-index "$(printf '%s' "$direct$divide" | sed 's/x0_n - (1/x0_n - (2/')"
claim 3 opposite "$direct¬($positive)"
defs=$(printf '%s\n' "$base" | sed 's/x0_base \*/x0_count */')
defs="$defs
"
claim 3 changed-factor "$direct$step"
defs=$(printf '%s\n' "$base" | sed 's/then (1/then (0/')
defs="$defs
"
claim 3 wrong-base "$direct$positive"
defs=$(printf '%s\n' "$base" | sed 's/x0_count - (1/x0_count - (2/')
defs="$defs
"
claim 3 wrong-step "$direct$step"
defs=$(printf '%s\n' "$base" | sed 's/x0_count ≥/x0_count >/')
defs="$defs
"
claim 3 changed-domain "$direct$positive"
defs=$(printf '%s\n' "$base" | sed 's/makoto_decreasing/other/')
defs="$defs
"
claim 3 malformed-measure "$direct$step"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Power recurrence controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 657d2fe569a9057deb6640627011e05b3d5b606a5b390b280ea82b8bea152919 ]
    grep -q '^total 2804 .* open 406$' "$tmp/out"
    echo 'Matched the ordered list of 406 open Norito statements.'
fi
