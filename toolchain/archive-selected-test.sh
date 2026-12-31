#!/bin/sh
# Select a known absent result, retaining the full condition on a witness.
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
    "$derive" archive-coverage-v42 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* selections 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_choose (x0_a : Int) : Int :=
  @ite Int (x0_a = (2 : Int)) (Classical.propDecidable _) (4 : Int) (5 : Int)

def m_sample.sf_contains (x0_n : Int) (x0_result : Option Int) : Prop :=
  match x0_result with | some b0_i => True | none => (¬(∃ b1_i : Int, (((2 : Int) ≤ b1_i) ∧ (b1_i < (5 : Int))) ∧ ((MakotoPkg.m_sample.sf_choose b1_i) = x0_n)))

end MakotoPkg
'
defs=$base
test='∀ (x0_arg : Int) (cr1 : Option Int) (cr2 : Option Int) (t0_0 : Option Int),
  (h1 : x0_arg = (4 : Int)) →
  '
alias='  (h3 : t0_0 = cr1) →
  (h4 : (Option.isSome t0_0) = false) →
  False'
predicate='(h2 : MakotoPkg.m_sample.sf_contains x0_arg cr1) →
'
arms='(h2 : match cr1 with | some b0_payload => True | none => (x0_arg > (6 : Int))) →
'
positive="$test$predicate$alias"
selection="$test$arms$alias"
claim 0 contradiction "$positive"
claim 0 direct "$selection"
claim 3 admitted "$(printf '%s' "$positive" | sed 's/x0_arg = (4/x0_arg = (9/')"
claim 3 present "$(printf '%s' "$positive" | sed 's/= false/= true/')"
claim 3 unbound "$(printf '%s' "$positive" | sed '/(h3 :/d')"
claim 3 missing-test "$(printf '%s' "$selection" | sed '/(h4 :/d')"
claim 3 changed-arm "$(printf '%s' "$selection" | sed 's/> (6/< (6/')"
claim 3 changed-option "$(printf '%s' "$selection" | sed 's/t0_0 = cr1/t0_0 = cr2/')"
claim 3 guarded-test "$(printf '%s' "$selection" | sed 's/h4 : /h4 : (false = true) → /')"
claim 3 guarded-alias "$(printf '%s' "$positive" | sed 's/h3 : /h3 : (false = true) → /')"
claim 3 wrong-type "$(printf '%s' "$selection" | sed 's/t0_0 : Option Int/t0_0 : Int/')"
claim 3 different-result "$(printf '%s' "$positive" | sed 's/False$/x0_arg = (8 : Int)/')"
defs=$(printf '%s' "$base" | sed 's/(4 : Int)/(3 : Int)/')
defs="$defs
"
claim 3 changed-definition "$positive"
defs=$(printf '%s' "$base" | sed 's/(5 : Int)/(2 : Int)/g')
defs="$defs
"
claim 3 empty "$positive"
defs=$(printf '%s' "$base" | sed 's/≤ b1_i/< b1_i/')
defs="$defs
"
claim 3 strict-lower "$positive"
defs=$(printf '%s' "$base" | sed 's/∃ b1_i/∀ b1_i/')
defs="$defs
"
claim 3 changed-quantifier "$positive"
defs=$(printf '%s' "$base" | sed 's/¬(∃/(∃/')
defs="$defs
"
claim 3 changed-polarity "$positive"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Negative option controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = a91f667bf083f8a4d1037de3c1732d4e6b6ffa91889b4efa34612677c27aa829 ]
    grep -q '^total 2804 .* open 310$' "$tmp/out"
    echo 'Matched the ordered list of 310 open Norito statements.'
fi
