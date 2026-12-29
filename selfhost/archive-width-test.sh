#!/bin/sh
# Measure a guarded quotient recurrence using the radix in its declaration.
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
    "$derive" archive-coverage-v39 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* widths 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_count (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n < (10 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_sample.sf_count (x0_n / (10 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
domain='∀ (x0_input : Int),
  (h1 : ((0 : Int) ≤ x0_input) ∧ (x0_input ≤ (18446744073709551615 : Int))) →
  '
fx='(MakotoPkg.m_sample.sf_count x0_input)'
fy='(MakotoPkg.m_sample.sf_count x1_work)'
bound="$domain((1 : Int) ≤ $fx) ∧ ($fx ≤ (20 : Int))"
chain='∀ (x0_input : Int) (t0_0 : Int) (x1_work : Int),
  (h1 : x0_input ≥ (10 : Int)) →
  (h2 : t0_0 = (x0_input / (10 : Int))) →
  (h3 : x1_work = t0_0) →
  '
step="$chain$fx = ((1 : Int) + $fy)"
claim 0 upper "$bound"
claim 0 small "$domain(x0_input < (10 : Int)) → ($fx = (1 : Int))"
claim 0 large "$domain(x0_input ≥ (10 : Int)) → ((2 : Int) ≤ $fx)"
claim 0 quotient "$step"
claim 3 wrong-bound "$domain$fx ≤ (19 : Int)"
claim 3 wrong-base "$domain(x0_input ≤ (10 : Int)) → ($fx = (1 : Int))"
claim 3 wrong-step "$chain$fx = ((2 : Int) + $fy)"
claim 3 wrong-divisor "$(printf '%s' "$step" | sed 's@/ (10 : Int)@/ (11 : Int)@')"
claim 3 wrong-guard "$(printf '%s' "$step" | sed 's/≥ (10 : Int)/≥ (9 : Int)/')"
claim 3 conditional "$(printf '%s' "$step" | sed 's/h2 : t0_0 = (x0_input \/ (10 : Int))/h2 : (x0_input > (12 : Int)) → (t0_0 = (x0_input \/ (10 : Int)))/')"
claim 3 broken-alias "$(printf '%s' "$step" | sed 's/x1_work = t0_0/x1_work = x0_input/')"
claim 3 unbounded "$(printf '%s' "$bound" | sed '/(h1 :/d')"
defs=$(printf '%s\n' "$base" | sed 's/then (1 : Int)/then (0 : Int)/')'
'
claim 3 wrong-equation "$bound"
defs=$(printf '%s\n' "$base" | sed 's@/ (10 : Int)@/ (9 : Int)@')'
'
claim 3 different-radix "$bound"
defs=$(printf '%s\n' "$base" | sed 's/(10 : Int)/(1 : Int)/g')'
'
claim 3 no-decrease "$bound"
defs=$(printf '%s\n' "$base" | sed 's/(10 : Int)/(0 : Int)/g')'
'
claim 3 zero-radix "$bound"
defs=$(printf '%s\n' "$base" | sed 's/(10 : Int)/(2 : Int)/g')'
'
claim 0 binary "$domain$fx ≤ (64 : Int)"
claim 3 binary-width "$domain$fx ≤ (63 : Int)"
defs=$(printf '%s\n' "$base" | sed 's/decreasing_by makoto_decreasing/decreasing_by missing/')'
'
claim 3 bad-termination "$bound"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Digit count controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d8543eb954cca56a59126ed491953c3a31f6151ecfc328c7ef353871cc152586 ]
    grep -q '^total 2804 .* open 321$' "$tmp/out"
    echo 'Matched the ordered list of 321 open Norito statements.'
fi
