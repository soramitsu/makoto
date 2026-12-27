#!/bin/sh
# Check a stored element and preserve earlier reads or a whole prefix.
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
    "$derive" archive-coverage-v48 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* positions 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_offset (x0_data : List Int) (x0_i : Int) : Int :=
  (Makoto.Seq.get x0_data x0_i) + (1 : Int)

end MakotoPkg
'
defs=$base
reads='∀ (x0_tag : List Int) (x1_out : List Int) (x2_out : List Int) (x0_end : Int) (t0_0 : Int),
  (h0 : (0 : Int) ≤ (Makoto.Seq.len x0_tag)) →
  (h1 : (Makoto.Seq.len x0_tag) < x0_end) →
  (h2 : t0_0 = x0_end) →
  (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 < (Makoto.Seq.len x1_out))) →
  (h4 : (Makoto.Seq.get x1_out (Makoto.Seq.len x0_tag)) = (21 : Int)) →
  (h5 : x2_out = (Makoto.Seq.update x1_out t0_0 (22 : Int))) →
  ((Makoto.Seq.get x2_out (Makoto.Seq.len x0_tag)) = (21 : Int)) ∧ ((Makoto.Seq.get x2_out x0_end) = (22 : Int))'
claim 0 earlier-and-written "$reads"
claim 3 overlap "$(printf '%s' "$reads" | sed 's/x0_tag) < x0_end/x0_tag) ≤ x0_end/')"
claim 3 outside "$(printf '%s' "$reads" | sed 's/t0_0 < (Makoto/t0_0 ≤ (Makoto/')"
claim 3 incorrect-store "$(printf '%s' "$reads" | sed '/(h5 :/s/(22 : Int)/(23 : Int)/')"
claim 3 guarded-history "$(printf '%s' "$reads" | sed 's/h4 : /h4 : (false = true) → /')"
claim 3 disjunction "$(printf '%s' "$reads" | sed 's/h4 : /h4 : (true = true) ∨ /')"
prefix='∀ (x0_tag : Option Int) (x0_src : List Int) (x1_out : List Int) (x2_out : List Int) (x0_at : Int) (x1_i : Int) (x2_i : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int),
  (h0 : x0_tag = (none : Option Int)) →
  (h1 : (0 : Int) ≤ x0_at) →
  (h2 : x2_i = (x1_i + (1 : Int))) →
  (h3 : t0_0 = (x0_at + x1_i)) →
  (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 < (Makoto.Seq.len x1_out))) →
  (h5 : ∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < x1_i)) → ((Makoto.Seq.get x1_out (x0_at + b4_j)) = (MakotoPkg.m_test.sf_offset x0_src b4_j))) →
  (h6 : t1_0 = (Makoto.Seq.get x0_src x1_i)) →
  (h7 : t2_0 = (t1_0 + (1 : Int))) →
  (h8 : x2_out = (Makoto.Seq.update x1_out t0_0 t2_0)) →
  ∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < x2_i)) → ((Makoto.Seq.get x2_out (x0_at + b4_j)) = (MakotoPkg.m_test.sf_offset x0_src b4_j))'
claim 0 grow "$prefix"
claim 3 missing-prior "$(printf '%s' "$prefix" | sed '/(h5 :/d')"
claim 3 altered-prior "$(printf '%s' "$prefix" | sed '/(h5 :/s/sf_offset x0_src/sf_offset x1_out/')"
claim 3 wrong-step "$(printf '%s' "$prefix" | sed '/(h2 :/s/(1 : Int)/(2 : Int)/')"
claim 3 wrong-address "$(printf '%s' "$prefix" | sed '/(h3 :/s/+ x1_i/+ x2_i/')"
claim 3 wrong-input "$(printf '%s' "$prefix" | sed '/(h6 :/s/x0_src/x1_out/')"
claim 3 changed-element "$(printf '%s' "$prefix" | sed '/(h7 :/s/(1 : Int)/(2 : Int)/')"
defs=$(printf '%s' "$base" | sed 's/+ (1 : Int)/+ (2 : Int)/')
defs="$defs
"
claim 3 changed-schema "$prefix"
defs=$(printf '%s' "$base" | sed 's/get x0_data x0_i/get x0_src x0_i/')
defs="$defs
"
claim 3 free-name "$prefix"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Element preservation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 7ac1175ebf5420cdb323d895597b0bfb6cfff35ac118d7eb5b6aab5f02e61166 ]
    grep -q '^total 2804 .* open 279$' "$tmp/out"
    echo 'Matched the ordered list of 279 open Norito statements.'
fi
