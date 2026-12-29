#!/bin/sh
# Unfold predicates in tested equivalences and the selected result arm.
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
    "$derive" archive-coverage-v24 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* composed 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_sample.T_Cell where
  f_count : Int

def m_sample.sf_less (x0_a : Int) (x0_b : Int) : Prop :=
  x0_a < x0_b

def m_sample.sf_small (x0_z : Int) : Prop :=
  MakotoPkg.m_sample.sf_less x0_z (4 : Int)

end MakotoPkg
'
defs=$base
equivalence='∀ (x0_x : MakotoPkg.m_sample.T_Cell),
  (x0_x.f_count < (4 : Int)) ↔ (MakotoPkg.m_sample.sf_small x0_x.f_count)'
claim 0 equivalence "$equivalence"
claim 3 reversed '∀ (x0_x : MakotoPkg.m_sample.T_Cell),
  (x0_x.f_count > (4 : Int)) ↔ (MakotoPkg.m_sample.sf_small x0_x.f_count)'
none='t0_0 = (none : Option Int)'
negative='(¬(MakotoPkg.m_sample.sf_small x0_x))'
selected() {
    claim "$1" "$2" "∀ (x0_x : Int) (t0_0 : Option Int) (t0_1 : Option Int),
  (h1 : (4 : Int) ≤ x0_x) →
  (h2 : $3) →
  match t0_0 with | some b0_n => False | none => ((x0_x = x0_x) ∧ $4)"
}
selected 0 none "$none" "$negative"
selected 3 wrong-term 't0_1 = (none : Option Int)' "$negative"
selected 3 wrong-arm 't0_0 = (some (8 : Int))' "$negative"
selected 3 disjunction "($none) ∨ True" "$negative"
selected 3 conditional "False → ($none)" "$negative"
selected 3 lost-negation "$none" '(MakotoPkg.m_sample.sf_small x0_x)'
selected 3 capture "$none" '(¬(MakotoPkg.m_sample.sf_small b0_n))'
flip() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    claim 3 "$1" "$equivalence"
}
flip comparison 's/x0_a < x0_b/x0_a ≤ x0_b/'
flip duplicate 's/x0_b/x0_a/g'
flip missing 's/def m_sample.sf_less /def m_sample.sf_other /'
flip cycle 's/MakotoPkg.m_sample.sf_less x0_z (4 : Int)/MakotoPkg.m_sample.sf_small x0_z/'
flip wrong-sort 's/ : Prop :=/ : Int :=/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Nested predicate controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fed12658476fe13378e812e419c5a91b78bd0bcfecdfb433c128a4ec2910b56a ]
    grep -q '^total 2804 .* open 448$' "$tmp/out"
    echo 'Matched the ordered list of 448 open Norito statements.'
fi
