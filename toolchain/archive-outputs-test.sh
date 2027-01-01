#!/bin/sh
# A known output follows from its exact length and every element equation.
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
    "$derive" archive-coverage-v35 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* outputs 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_ramp (x0_start : Int) (x0_out : List Int) : Prop :=
  ((0 : Int) ≤ x0_start) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_out))) → ((Makoto.Seq.get x0_out b0_i) = (x0_start + b0_i)))

end MakotoPkg
'
defs=$base
direct='∀ (x0_orig : List Int) (x0_expected : List Int) (cr1 : Bool) (cw1_0 : List Int) (x0_ok : Bool) (x1_out : List Int),
  (h1 : x0_expected = ([(7 : Int), (8 : Int), (9 : Int)] : List Int)) →
  (h2 : x0_orig = (List.replicate (3 : Nat) (0 : Int))) →
  (h3 : (Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_orig)) →
  (h4 : (cr1 = true) ↔ ((Makoto.Seq.len cw1_0) = (3 : Int))) →
  (h5 : (cr1 = true) → (MakotoPkg.m_sample.sf_ramp (7 : Int) cw1_0)) →
  (h6 : (¬(cr1 = true)) → (cw1_0 = x0_orig)) →
  (h7 : x0_ok = cr1) →
  (h8 : x1_out = cw1_0) →
  (x0_ok = true) ∧ (x1_out = x0_expected)'
refused=$(printf '%s' "$direct" | sed '/h4 : /s/(3 : Int)/(4 : Int)/;s/(x0_ok = true) ∧ (x1_out = x0_expected)/(¬(x0_ok = true)) ∧ (x1_out = x0_orig)/')
claim 0 manufactured "$direct"
claim 0 refused "$refused"
claim 3 wrong-size "$(printf '%s' "$direct" | sed '/h4 : /s/(3 : Int)/(4 : Int)/')"
claim 3 unknown-size "$(printf '%s' "$direct" | sed '/h3 : /d')"
claim 3 false-middle "$(printf '%s' "$direct" | sed 's/(8 : Int)/(7 : Int)/')"
claim 3 wrong-length "$(printf '%s' "$direct" | sed 's/, (9 : Int)//')"
claim 3 changed-input "$(printf '%s' "$direct" | sed '/h5 : /s/(7 : Int)/(8 : Int)/')"
claim 3 implication "$(printf '%s' "$direct" | sed 's/ ↔ / → /')"
claim 3 wrong-guard "$(printf '%s' "$direct" | sed '/h5 : /s/ = true/ = false/')"
claim 3 missing-result "$(printf '%s' "$direct" | sed '/h5 : /d')"
claim 3 missing-else "$(printf '%s' "$refused" | sed '/h6 : /d')"
defs=$(printf '%s\n' "$base" | sed 's/(x0_start + b0_i)/(Makoto.Seq.get x0_out b0_i)/')
defs="$defs
"
claim 3 reflexive "$direct"
defs=$(printf '%s\n' "$base" | sed 's/≤ b0_i/< b0_i/')
defs="$defs
"
claim 3 incomplete "$direct"
defs=$(printf '%s\n' "$base" | sed 's/ ∧ (∀/ ∨ (∀/')
defs="$defs
"
claim 3 disjunction "$direct"
defs=$(printf '%s\n' "$base" | sed 's/x0_out b0_i/x0_out (0 : Int)/')
defs="$defs
"
claim 3 wrong-index "$direct"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Output evaluation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b68ca26b33a97436e0f2b727f449155c5ccc6757beb4f2d367c6d257b84ddc31 ]
    grep -q '^total 2804 .* open 354$' "$tmp/out"
    echo 'Matched the ordered list of 354 open Norito statements.'
fi
