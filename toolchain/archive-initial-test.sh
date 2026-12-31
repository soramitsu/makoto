#!/bin/sh
# Require both the original recursive declaration guard and the selected base test.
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
    "$derive" archive-coverage-v14 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_first (x2_value : Int) (x2_depth : Int) : Int :=
  if g0 : (x2_value > (0 : Int)) ∧ (x2_depth ≥ (0 : Int)) then (if c1 : x2_depth = (0 : Int) then x2_value else (MakotoPkg.m_sample.sf_first x2_value (x2_depth - (1 : Int)))) else (0 : Int)
termination_by (x2_depth + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_prefix (x3_data : List Int) (x3_at : Int) (x3_end : Int) : List Int :=
  @dite (List Int) (((0 : Int) ≤ x3_at) ∧ (x3_at ≤ x3_end)) (Classical.propDecidable _) (fun g0 => if c1 : x3_end = x3_at then x3_data else (MakotoPkg.m_sample.sf_prefix x3_data x3_at (x3_end - (1 : Int)))) (fun g0 => ([] : List Int))
termination_by ((x3_end - x3_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* initial 1 open 0$' "$tmp/out"
    fi
}
base=$defs
first=MakotoPkg.m_sample.sf_first
prefix=MakotoPkg.m_sample.sf_prefix
check_first() {
    claim "$1" "$2" "∀ (x0_v : Int) (x0_n : Int),
  (h1 : $3) →
  (h2 : $4) →
  $5 = ($first x0_v x0_n)"
}
positive='x0_v > (0 : Int)'
zero='x0_n = (0 : Int)'
check_first 0 selected "$positive" "$zero" x0_v
check_first 3 wrong "$positive" "$zero" '((1 : Int) + x0_v)'
check_first 3 no-domain True "$zero" x0_v
check_first 3 negative 'x0_v = (-1 : Int)' "$zero" x0_v
check_first 3 non-base "$positive" 'x0_n = (2 : Int)' x0_v
check_first 3 disjunct "$positive" '(x0_n = (0 : Int)) ∨ (x0_n = (1 : Int))' x0_v
check_first 3 not-zero "$positive" 'x0_n > (0 : Int)' x0_v
check_first 3 alias "$positive" "$zero" x0_n
check_list() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x0_at : Int) (x0_end : Int),
  (h1 : $3) →
  (h2 : $4) →
  $5 = ($prefix x0_data x0_at x0_end)"
}
at_sign='(0 : Int) ≤ x0_at'
same='x0_at = x0_end'
check_list 0 identical "$at_sign" "$same" x0_data
check_list 3 other "$at_sign" "$same" '([] : List Int)'
check_list 3 negative-start 'x0_at = (-1 : Int)' "$same" x0_data
check_list 3 later "$at_sign" 'x0_at < x0_end' x0_data
check_list 3 not-implied "$at_sign" 'x0_at ≤ x0_end' x0_data
change() {
    defs=$(printf '%s' "$base" | sed "$1")
    defs="$defs
"
    [ "$base" != "$defs" ]
}
change 's/then x2_value else/then x2_depth else/'
check_first 3 selected-value "$positive" "$zero" x0_v
change 's/then x2_value else/then g0 else/'
check_first 3 escaping-proof "$positive" "$zero" x0_v
change 's/x2_value > (0/x2_value > (1/'
check_first 3 changed-domain "$positive" "$zero" x0_v
change 's/if c1 : x2_depth = (0/if c1 : x2_depth = (1/'
check_first 3 changed-test "$positive" "$zero" x0_v
change 's/else (0 : Int)$/else x2_value/'
check_first 0 same-default True "$zero" x0_v
check_first 3 same-default-not-base True True x0_v
change 's/x2_depth + (1 : Int)/x2_depth + (2 : Int)/'
check_first 3 unsupported-measure "$positive" "$zero" x0_v
change 's/if c1 : x3_end = x3_at/if c1 : x3_end = (9 : Int)/'
check_list 3 changed-limit "$at_sign" "$same" x0_data
change 's/then x3_data else/then ([] : List Int) else/'
check_list 3 changed-return "$at_sign" "$same" x0_data
change 's/x3_at : Int/x3_end : Int/'
check_list 3 duplicate-parameter "$at_sign" "$same" x0_data
change 's/namespace MakotoPkg/namespace Different/'
check_first 3 namespace "$positive" "$zero" x0_v
defs="$base$base"
check_first 3 duplicate-definition "$positive" "$zero" x0_v
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Recursive entry controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 9f17bcb868ba604eab004db9e718075ba20b0e2803ee7b3226180967711954b1 ]
    grep -q '^total 2804 .* open 534$' "$tmp/out"
    echo 'Matched the ordered list of 534 open Norito statements.'
fi
