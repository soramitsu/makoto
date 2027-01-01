#!/bin/sh
# Check power evaluations, strict lower bounds and the carried quotient.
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
    "$derive" archive-coverage-v31 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* scales 1 open 0$' "$tmp/out"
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
none='∀ (x0_n : Int) (t0_0 : Option Int),
  (h1 : x0_n = (3 : Int)) →
  (h2 : t0_0 = (none : Option Int)) →
  match t0_0 with | some b0_n => False | none => ((MakotoPkg.m_sample.sf_factor (2 : Int) x0_n) = (8 : Int))'
minimum='∀ (x0_n : Int) (x0_scale : Int),
  (h1 : x0_scale > (1 : Int)) →
  (h2 : x0_n > (0 : Int)) →
  ((0 : Int) ≤ x0_n) ∧ ((1 : Int) < (MakotoPkg.m_sample.sf_factor x0_scale x0_n))'
carry='∀ (x0_q : Int) (x1_q : Int) (x0_v : Int) (x0_n : Int) (x1_n : Int),
  (h1 : (0 : Int) ≤ x0_n) →
  (h2 : x1_n = (x0_n + (1 : Int))) →
  (h3 : x0_q = (x0_v / (MakotoPkg.m_sample.sf_factor (3 : Int) x0_n))) →
  (h4 : x1_q = (x0_q / (3 : Int))) →
  x1_q = (x0_v / (MakotoPkg.m_sample.sf_factor (3 : Int) x1_n))'
claim 0 closed "$none"
claim 0 strictly-positive "$minimum"
claim 0 carried "$carry"
claim 3 wrong-exponent "$(printf '%s' "$none" | sed 's/(3 : Int)/(4 : Int)/')"
claim 3 missing-equation "$(printf '%s' "$none" | sed 's/h1 : /h1 : False → /')"
claim 3 unknown-arm "$(printf '%s' "$none" | sed 's/h2 : /h2 : False → /')"
claim 3 out-of-range "$(printf '%s' "$none" | sed 's/(3 : Int)/(64 : Int)/;s/(8 : Int)/(0 : Int)/')"
claim 3 zero-exponent "$(printf '%s' "$minimum" | sed 's/x0_n > /x0_n ≥ /')"
claim 3 unit-base "$(printf '%s' "$minimum" | sed 's/x0_scale > /x0_scale ≥ /')"
claim 3 false-conjunct "$(printf '%s' "$minimum" | sed 's/≤ x0_n/< x0_n/;s/((0 : Int)/((2 : Int)/')"
claim 3 shifted "$(printf '%s' "$carry" | sed 's/+ (1/+ (2/')"
claim 3 mixed-base "$(printf '%s' "$carry" | sed 's/x0_q \/ (3/x0_q \/ (2/')"
claim 3 missing-carried "$(printf '%s' "$carry" | sed 's/h3 : /h3 : False → /')"
defs=$(printf '%s\n' "$base" | sed 's/then (1/then (0/')
defs="$defs
"
claim 3 changed-value "$none"
claim 3 changed-minimum "$minimum"
claim 3 changed-carried "$carry"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Power evaluation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 67e07957998619f86b3a46a350586e17cd9a348e8e85ced9bcf59ea51f796370 ]
    grep -q '^total 2804 .* open 400$' "$tmp/out"
    echo 'Matched the ordered list of 400 open Norito statements.'
fi
