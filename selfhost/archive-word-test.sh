#!/bin/sh
# Check byte capacities at a guarded shift and both return outcomes.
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
    "$derive" archive-coverage-v54 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* words 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_size (x0_n : Int) : Prop :=
  (((x0_n = (1 : Int)) ∨ (x0_n = (2 : Int))) ∨ (x0_n = (4 : Int))) ∨ (x0_n = (8 : Int))

def m_test.sf_limit (x0_base : Int) (x0_count : Int) : Int :=
  if g0 : (x0_base > (0 : Int)) ∧ (x0_count ≥ (0 : Int)) then (if c1 : x0_count = (0 : Int) then (1 : Int) else (x0_base * (MakotoPkg.m_test.sf_limit x0_base (x0_count - (1 : Int))))) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
domain='MakotoPkg.m_test.sf_size x0_n'
limit='(MakotoPkg.m_test.sf_limit (256 : Int) x0_n)'
head="∀ (x0_n : Int) (x0_value : Int) (x0_k : Int) (x0_result : Option Int) (x0_flag : Bool) (x0_art : Bool) (x0_test : Bool) (x0_q : Int) (x0_at : Int) (x0_end : Int),
  (h0 : (x0_test = true) ↔ ($domain)) →
  (h1 : x0_test = true) →
  (h2 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →
  (h3 : (x0_flag = true) → (x0_k = (x0_n * (8 : Int)))) →
  (h4 : (x0_flag = true) → (x0_q = (x0_value / (Makoto.pow2 x0_k)))) →"
ok="$head
  (h5 : x0_flag = (decide (x0_n < (8 : Int)))) →
  (h6 : (x0_flag = true) → (x0_q = (0 : Int))) →"
size="$ok
  (x0_n ≤ (8 : Int)) ∧ (x0_value < $limit)"
claim 0 fits "$size"
claim 3 no_guard "$(printf '%s' "$size" | sed '/(h5 :/d')"
claim 3 no_quotient "$(printf '%s' "$size" | sed '/(h6 :/d')"
claim 3 different_guard "$(printf '%s' "$size" | sed 's/h4 : (x0_flag/h4 : (x0_art/')"
claim 3 different_shift "$(printf '%s' "$size" | sed 's/x0_n \* (8 : Int)/x0_n * (9 : Int)/')"
claim 3 reversed "$(printf '%s' "$size" | sed 's/x0_value < /x0_value ≥ /')"
claim 3 too_large "$(printf '%s' "$size" | sed 's/18446744073709551615/18446744073709551616/')"
claim 3 wrong_radix "$(printf '%s' "$size" | sed 's/(256 : Int)/(255 : Int)/')"
claim 3 wrong_exponent "$(printf '%s' "$size" | sed 's/(256 : Int) x0_n/(256 : Int) x0_k/')"
success="$ok
  (h7 : x0_end = (x0_at + x0_n)) →
  (h8 : x0_result = (some x0_end)) →
  match x0_result with | some b8_p => ((($domain) ∧ (b8_p = (x0_at + x0_n))) ∧ (x0_value < $limit)) | none => (x0_n = x0_at)"
claim 0 return "$success"
claim 3 different_sum "$(printf '%s' "$success" | sed 's/h7 : x0_end = (x0_at/h7 : x0_end = (x0_value/')"
failed="$head
  (h5 : x0_flag = true) →
  (h6 : x0_q ≠ (0 : Int)) →
  (h7 : x0_result = (none : Option Int)) →
  match x0_result with | some b8_p => (b8_p = x0_at) | none => ((x0_at = x0_at) ∧ ((x0_n = x0_at) ∨ (x0_value ≥ $limit)))"
claim 0 full "$failed"
claim 3 no_lower_bound "$(printf '%s' "$failed" | sed '/(h2 :/d')"
claim 3 zero "$(printf '%s' "$failed" | sed 's/x0_q ≠/x0_q =/')"
defs=$(printf '%s' "$base" | sed 's/x0_base \* /x0_base + /')
defs="$defs
"
claim 3 changed_recurrence "$size"
defs=$(printf '%s' "$base" | sed 's/x0_n = (8 : Int)/x0_n = (9 : Int)/')
defs="$defs
"
claim 3 changed_domain "$size"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Word capacity controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b7461451dc5f777ba7c55ab04de5b9fec48ae563a2afcf0e746cfb7d4807030e ]
    grep -q '^total 2804 .* open 262$' "$tmp/out"
    echo 'Matched the ordered list of 262 open Norito statements.'
fi
