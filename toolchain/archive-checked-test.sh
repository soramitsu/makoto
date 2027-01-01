#!/bin/sh
# Check closed Boolean equivalences and recursion on the largest unsigned word.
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
    "$derive" archive-coverage-v46 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* decisions 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_hit (x0_list : List Int) (x0_i : Int) : Prop :=
  (x0_i < (Makoto.Seq.len x0_list)) ∧ ((Makoto.Seq.get x0_list x0_i) = (31 : Int))

def m_test.sf_size (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n < (2 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_test.sf_size (x0_n / (2 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
accept='∀ (x0_list : List Int) (cr1 : Bool) (t0_0 : Bool) (x0_result : Bool),
  (h1 : x0_list = ([(31 : Int)] : List Int)) →
  (h2 : (cr1 = true) ↔ (MakotoPkg.m_test.sf_hit x0_list (0 : Int))) →
  (h3 : t0_0 = cr1) →
  (h4 : x0_result = t0_0) →
  x0_result = true'
outside=$(printf '%s' "$accept" | sed 's/x0_list (0 : Int)/x0_list (1 : Int)/')
claim 0 hit "$accept"
claim 0 outside "$(printf '%s' "$outside" | sed 's/^  x0_result = true/  ¬(x0_result = true)/')"
claim 3 wrong-value "$(printf '%s' "$accept" | sed 's/(31 : Int)/(32 : Int)/')"
claim 3 too-far "$outside"
claim 3 implication "$(printf '%s' "$accept" | sed 's/↔/→/')"
claim 3 guarded "$(printf '%s' "$accept" | sed 's/h2 : /h2 : (false = true) → /')"
claim 3 missing-alias "$(printf '%s' "$accept" | sed '/h3 : /d')"
claim 3 missing-argument "$(printf '%s' "$accept" | sed '/h1 : /d')"
max='∀ (x0_n : Int) (cr2 : Int) (x0_width : Int),
  (h1 : x0_n = (18446744073709551615 : Int)) →
  (h2 : cr2 = (MakotoPkg.m_test.sf_size x0_n)) →
  (h3 : x0_width = cr2) →
  x0_width = (64 : Int)'
claim 0 maximum "$max"
claim 3 wrong-width "$(printf '%s' "$max" | sed 's/(64 : Int)/(63 : Int)/')"
claim 3 wrong-argument "$(printf '%s' "$max" | sed 's/18446744073709551615/9223372036854775807/')"
defs=$(printf '%s' "$base" | sed 's/termination_by (x0_n /termination_by (x0_other /')
defs="$defs
"
claim 3 missing-measure "$max"
defs=$(printf '%s' "$base" | sed 's/x0_n \/ (2 : Int)/x0_n \/ (1 : Int)/')
defs="$defs
"
claim 3 nondecreasing "$max"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Context evaluation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = ae9cfc74f47bba5d88e875a9d4bc0580554fa939d4e768f0f17e45a61a6597b9 ]
    grep -q '^total 2804 .* open 293$' "$tmp/out"
    echo 'Matched the ordered list of 293 open Norito statements.'
fi
