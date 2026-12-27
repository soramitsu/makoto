#!/bin/sh
# Preserve divisibility across a stride and bound the next position.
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
    "$derive" archive-coverage-v44 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* strides 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Short | v_Long
deriving DecidableEq

end MakotoPkg
'
defs=$base
# Exercise stride reasoning in a context that already carries
# quotient facts from earlier calculations.
args=''
facts=''
n=1
while [ "$n" -le 32 ]; do
    args="$args (t${n}_0 : Int)"
    facts="$facts
  (h$((n + 10)) : t${n}_0 = (x0_at / ($((n + 99)) : Int))) →"
    n=$((n + 1))
done
header="∀ (x0_mode : MakotoPkg.m_sample.T_Mode) (x0_step : Int) (x0_at : Int) (x0_end : Int) (x1_at : Int) (x0_count : Int) (t0_0 : Int)$args,
  (h1 : x0_step = (match x0_mode with | MakotoPkg.m_sample.T_Mode.v_Short => (9 : Int) | MakotoPkg.m_sample.T_Mode.v_Long => (11 : Int))) →$facts
  "
init='(h2 : t0_0 = (x0_count * x0_step)) →
  (h3 : x0_end = (x0_at + t0_0)) →
  ((x0_end - x0_at) % x0_step) = (0 : Int)'
step='(h2 : ((x0_end - x0_at) % x0_step) = (0 : Int)) →
  (h3 : x0_at < x0_end) →
  (h4 : x1_at = (x0_at + x0_step)) →
  '
condition='x1_at ≤ x0_end'
result='((x0_end - x1_at) % x0_step) = (0 : Int)'
inside="$header$step$condition"
remaining="$header$step$result"
claim 0 begin "$header$init"
claim 0 endpoint "$inside"
claim 0 next "$remaining"
claim 3 missing-premise "$(printf '%s' "$inside" | sed '/(h2 :/d')"
claim 3 weak-guard "$(printf '%s' "$inside" | sed 's/x0_at </x0_at ≤/')"
claim 3 guarded "$(printf '%s' "$inside" | sed 's/h2 : /h2 : (false = true) → /')"
claim 3 unit-remainder "$(printf '%s' "$inside" | sed 's/) = (0 : Int)/) = (1 : Int)/')"
claim 3 mismatched-divisor "$(printf '%s' "$remaining" | sed 's/(x0_end - x0_at) % x0_step/(x0_end - x0_at) % (5 : Int)/')"
claim 3 mismatched-end "$header$step((x0_count - x1_at) % x0_step) = (0 : Int)"
claim 3 different-offset "$(printf '%s' "$remaining" | sed 's/x0_at + x0_step/x0_at + (1 : Int)/')"
claim 3 different-product "$(printf '%s' "$header$init" | sed 's/x0_count \* x0_step/x0_count * (7 : Int)/')"
claim 3 conditional-product "$(printf '%s' "$header$init" | sed 's/h2 : /h2 : (false = true) → /')"
claim 3 zero-divisor "$(printf '%s' "$inside" | sed 's/(11 : Int)/(0 : Int)/')"
claim 3 missing-row "$(printf '%s' "$inside" | sed 's/ | MakotoPkg.m_sample.T_Mode.v_Long => (11 : Int)//')"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Stride controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fb6db976eca26222d9203de6903e8ac2665afc8836ba19420de33303a7981034 ]
    grep -q '^total 2804 .* open 302$' "$tmp/out"
    echo 'Matched the ordered list of 302 open Norito statements.'
fi
