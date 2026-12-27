#!/bin/sh
# Check write boundaries and both possible paths through a guarded update.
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
    "$derive" archive-coverage-v51 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* spans 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_scope (x0_src : List Int) (x0_dst : List Int) (x0_lo : Int) (x0_hi : Int) : Prop :=
  ((((0 : Int) ≤ x0_lo) ∧ ((x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_dst)))) ∧ ((Makoto.Seq.len x0_src) = (Makoto.Seq.len x0_dst))) ∧ (∀ b7_k : Int, (((0 : Int) ≤ b7_k) ∧ (b7_k < (Makoto.Seq.len x0_src))) → (((b7_k < x0_lo) ∨ (b7_k ≥ x0_hi)) → ((Makoto.Seq.get x0_dst b7_k) = (Makoto.Seq.get x0_src b7_k))))

def m_test.sf_closed : Prop :=
  False

end MakotoPkg
'
defs=$base
head='∀ (x0_tag : Option Int) (x0_branch : Bool) (x0_data : List Int) (x1_data : List Int) (x2_data : List Int) (x3_data : List Int) (x4_data : List Int) (x0_before : List Int) (t1_0 : Int),
  (h0 : x0_tag = (none : Option Int)) →
  (h1 : (4 : Int) ≤ (Makoto.Seq.len x0_data)) →
  (h2 : t1_0 = (3 : Int)) →
  '
suffix="$head(h3 : MakotoPkg.m_test.sf_scope x0_data x1_data (0 : Int) (2 : Int)) →
  (h4 : x2_data = x1_data) →
  ∀ b3_j : Int, (((2 : Int) ≤ b3_j) ∧ (b3_j < (Makoto.Seq.len x2_data))) → ((Makoto.Seq.get x2_data b3_j) = (Makoto.Seq.get x0_data b3_j))"
prefix="$head(h3 : x0_before = x0_data) →
  (h4 : x1_data = (Makoto.Seq.update x0_data t1_0 (13 : Int))) →
  ∀ b3_j : Int, (((0 : Int) ≤ b3_j) ∧ (b3_j < (3 : Int))) → ((Makoto.Seq.get x0_before b3_j) = (Makoto.Seq.get x1_data b3_j))"
both="$head(h3 : MakotoPkg.m_test.sf_scope x0_data x1_data (0 : Int) (1 : Int)) →
  (h4 : (x0_branch = true) → (MakotoPkg.m_test.sf_scope x1_data x2_data (1 : Int) (3 : Int))) →
  (h5 : (x0_branch = true) → (x3_data = x2_data)) →
  (h6 : (x0_branch = false) → (x3_data = x1_data)) →
  (h7 : x4_data = (Makoto.Seq.update x3_data t1_0 (13 : Int))) →
  MakotoPkg.m_test.sf_scope x0_data x4_data (0 : Int) (4 : Int)"
claim 0 suffix "$suffix"
claim 0 prefix "$prefix"
claim 0 both "$both"
claim 3 overlap-suffix "$(printf '%s' "$suffix" | sed '/h3 :/s/(2 : Int)/(3 : Int)/')"
claim 3 overlap-prefix "$(printf '%s' "$prefix" | sed '/h2 :/s/(3 : Int)/(2 : Int)/')"
claim 3 guarded "$(printf '%s' "$suffix" | sed 's/h3 : /h3 : (x0_branch = true) → (/; /h3 :/s/) →$/)) →/')"
claim 3 unrelated-list "$(printf '%s' "$suffix" | sed 's/x2_data = x1_data/x2_data = x3_data/')"
claim 3 alias-missing "$(printf '%s' "$prefix" | sed '/(h3 :/d')"
claim 3 one-arm-only "$(printf '%s' "$both" | sed '/(h6 :/d')"
claim 3 other-arm-only "$(printf '%s' "$both" | sed '/(h5 :/d')"
claim 3 different-guard "$(printf '%s' "$both" | sed '/h4 :/s/true/false/')"
claim 3 invalid-endpoint "$(printf '%s' "$both" | sed '/h1 :/s/(4 : Int)/(3 : Int)/')"
claim 3 last-write-outside "$(printf '%s' "$both" | sed '/h2 :/s/(3 : Int)/(4 : Int)/')"
claim 3 earlier-write-outside "$(printf '%s' "$both" | sed '/h4 :/s/(3 : Int)/(5 : Int)/')"
claim 3 different-index "$(printf '%s' "$prefix" | sed 's/get x1_data b3_j/get x1_data t1_0/')"
claim 3 bare-proposition "$head"'MakotoPkg.m_test.sf_closed'
claim 3 short-read "$head"'∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b0_i) = (0 : Int))'
defs=$(printf '%s' "$base" | sed 's/b7_k ≥ x0_hi/b7_k > x0_hi/')
defs="$defs
"
claim 3 weakened-boundary "$suffix"
defs=$(printf '%s' "$base" | sed 's/get x0_src b7_k/get x0_dst b7_k/')
defs="$defs
"
claim 3 no-preservation "$both"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Write boundary controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b3dc02f0a19ba96156970476acf0f058c5f82ef314948319d5cd4413c731e91a ]
    grep -q '^total 2804 .* open 270$' "$tmp/out"
    echo 'Matched the ordered list of 270 open Norito statements.'
fi
