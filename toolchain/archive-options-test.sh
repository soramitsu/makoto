#!/bin/sh
# Run archive-coverage-test.sh separately to exercise the v1 rules.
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
    "$derive" archive-coverage-v3 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_positive (x0_y : Int) : Prop :=
  x0_y > (0 : Int)

def m_sample.sf_first (x0_y : Int) (x0_z : Int) : Prop :=
  x0_y > x0_z

def m_sample.sf_first_long (x0_y : Int) (x0_z : Int) : Prop :=
  x0_y < x0_z

def m_sample.sf_capture (x0_y : Int) : Prop :=
  ∀ b0_i : Int, b0_i = x0_y

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s3.postcondition.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s3.postcondition.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
prefix='∀ (x0_t : Option Int) (x0_n : Int),
  (h1 : x0_t = (some x0_n)) →
  '
claim 0 some "$prefix"'match x0_t with | some b0_x => (b0_x = x0_n) | none => False'
claim 3 some-wrong "$prefix"'match x0_t with | some b0_x => (b0_x > x0_n) | none => True'
prefix='∀ (x0_t : Option Int) (x0_n : Int),
  (h1 : x0_t = (none : Option Int)) →
  '
claim 0 none "$prefix"'match x0_t with | some b0_x => False | none => (x0_n = x0_n)'
claim 3 none-wrong "$prefix"'match x0_t with | some b0_x => True | none => (x0_n > x0_n)'
claim 3 both-possible '∀ (x0_t : Option Int) (x0_n : Int),
  match x0_t with | some b0_x => False | none => True'
claim 3 wrong-name '∀ (x0_t : Option Int) (x0_other : Option Int),
  (h1 : x0_t = (none : Option Int)) →
  match x0_other with | some b0_x => False | none => True'
prefix='∀ (x0_y : Int) (x0_z : Int),
  (h1 : x0_z > x0_y) →
  '
claim 0 simultaneous "$prefix"'MakotoPkg.m_sample.sf_first x0_z x0_y'
claim 3 argument-order "$prefix"'MakotoPkg.m_sample.sf_first x0_y x0_z'
claim 3 distinct-declaration "$prefix"'MakotoPkg.m_sample.sf_first_long x0_z x0_y'
claim 3 capture '∀ (b0_i : Int),
  MakotoPkg.m_sample.sf_capture b0_i'
pair() {
    claim "$1" "$2" "∀ (x0_t : Option Int) (x0_other : Option Int) (x0_n : Int),
  (h1 : x0_other = $3) →
  (h2 : match x0_t with | some b0_k => (b0_k $4 (0 : Int)) | none => True) →
  (h3 : match x0_other with | some b1_j => ((x0_n = b1_j) ∧ (x0_n = x0_n)) | none => (x0_n $5 (0 : Int))) →
  MakotoPkg.m_sample.sf_positive x0_n"
}
pair 0 shared-alias x0_t '>' '>'
grep -q ' options 1 ' "$tmp/out"
pair 3 different-option x0_other '>' '>'
pair 3 some-false x0_t '<' '>'
pair 3 none-false x0_t '>' '<'
claim 3 guarded-alias '∀ (x0_t : Option Int) (x0_other : Option Int) (x0_n : Int),
  (h1 : (x0_n > (0 : Int)) → (x0_other = x0_t)) →
  (h2 : match x0_t with | some b0_k => (b0_k > (0 : Int)) | none => True) →
  (h3 : match x0_other with | some b1_j => ((x0_n = b1_j) ∧ (x0_n = x0_n)) | none => (x0_n > (0 : Int))) →
  MakotoPkg.m_sample.sf_positive x0_n'
claim 3 disjunctive-witness '∀ (x0_t : Option Int) (x0_n : Int),
  (h1 : match x0_t with | some b0_k => (b0_k > (0 : Int)) | none => True) →
  (h2 : match x0_t with | some b1_j => ((x0_n = b1_j) ∨ (x0_n = x0_n)) | none => (x0_n > (0 : Int))) →
  MakotoPkg.m_sample.sf_positive x0_n'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Option archive controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d3462e699ace4d7c5f68fe924a38c91078f25804b37471220aad572de6c97080 ]
    grep -q '^total 2804 .* open 742$' "$tmp/out"
    echo 'Matched the ordered list of 742 open Norito statements.'
fi
