#!/bin/sh
# This diagnostic is for typed statements emitted by makoto-models.
# Tiny synthetic inventories below exercise separate negative branches.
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
    "$derive" archive-coverage-v1 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
claim() {
    printf 'namespace Synthetic\000sample::goal#d.spec_wf.1\000%s\000' "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.spec_wf.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}

prefix='∀ (x0_a : List Int) (x0_b : List Int) (x0_i : Int),
  (h1 : (Makoto.Seq.len x0_a) = (4 : Int)) →
  (h2 : x0_b = (Makoto.Seq.update x0_a x0_i (8 : Int))) →
  '
claim 0 update "$prefix"'(Makoto.Seq.len x0_b) = (4 : Int)'
claim 3 update-value "$prefix"'x0_a = x0_b'
claim 3 update-absent '∀ (x0_a : List Int) (x0_b : List Int),
  (h1 : (Makoto.Seq.len x0_a) = (4 : Int)) →
  (Makoto.Seq.len x0_b) = (4 : Int)'
claim 3 different-indices '∀ (x0_a : List Int),
  (Makoto.Seq.get x0_a (0 : Int)) = (Makoto.Seq.get x0_a (1 : Int))'
claim 3 different-terms '∀ (x0_a : List Int) (x0_b : List Int),
  (Makoto.Seq.get x0_a (0 : Int)) = (Makoto.Seq.get x0_b (0 : Int))'
claim 3 disjunction '∀ (x0_a : List Int),
  (h1 : ((Makoto.Seq.len x0_a) = (1 : Int)) ∨ ((Makoto.Seq.len x0_a) = (2 : Int))) →
  (Makoto.Seq.len x0_a) = (1 : Int)'
claim 3 omitted-branch '∀ (x0_a : List Int),
  (h1 : (Makoto.Seq.len x0_a) = (4 : Int)) →
  ((Makoto.Seq.len x0_a) = (4 : Int)) ∧ ((Makoto.Seq.get x0_a (1 : Int)) = (1 : Int))'
claim 0 arbitrary-index '∀ (x0_a : List Int),
  (h1 : (Makoto.Seq.len x0_a) = (4 : Int)) →
  ∀ b0_i : Int, ((0 : Int) ≤ b0_i) → ((b0_i < (0 : Int)) → ((Makoto.Seq.get x0_a b0_i) = (1 : Int)))'
claim 3 fresh-index '∀ (x0_a : List Int) (b0_i : Int),
  (h1 : b0_i = (4 : Int)) →
  ∀ b0_i : Int, b0_i = (4 : Int)'
prefix='∀ (x0_a : List Int) (x0_i : Int),
  (h1 : ((Makoto.Seq.len x0_a) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (7 : Int)))))) →
  '
claim 0 guarded "$prefix"'(Makoto.Seq.get x0_a (3 : Int)) ≤ (7 : Int)'
claim 3 wrong-upper "$prefix"'(Makoto.Seq.get x0_a (4 : Int)) ≤ (7 : Int)'
claim 3 wrong-value "$prefix"'(Makoto.Seq.get x0_a (3 : Int)) ≤ (6 : Int)'
claim 3 unguarded "$prefix"'(Makoto.Seq.get x0_a x0_i) ≤ (7 : Int)'
claim 3 negative-disjunction '∀ (x0_a : List Int),
  (h1 : ((Makoto.Seq.len x0_a) = (8 : Int)) ∨ (∀ w0 : Int, (Makoto.Seq.get x0_a w0) ≤ (7 : Int))) →
  (Makoto.Seq.get x0_a (3 : Int)) ≤ (7 : Int)'
claim 0 mask '∀ (x0_i : Int),
  (Makoto.band (16 : Nat) false x0_i (15 : Int)) ≤ (15 : Int)'
claim 3 mask-too-small '∀ (x0_i : Int),
  (Makoto.band (16 : Nat) false x0_i (15 : Int)) ≤ (14 : Int)'
claim 3 signed '∀ (x0_i : Int),
  (0 : Int) ≤ (Makoto.bor (16 : Nat) true x0_i (0 : Int))'
claim 0 unsigned '∀ (x0_i : Int),
  (0 : Int) ≤ (Makoto.bor (16 : Nat) false x0_i (0 : Int))'
claim 3 discarded-antecedent '∀ (x0_i : Int),
  (h1 : ((0 : Int) ≤ x0_i) → ((Makoto.band (16 : Nat) false x0_i (15 : Int)) ≤ (7 : Int))) →
  (Makoto.band (16 : Nat) false x0_i (15 : Int)) ≤ (7 : Int)'
good=$(pin "$tmp/input")
run "$tmp/input" 0000000000000000000000000000000000000000000000000000000000000000 1 wrong-pin
[ ! -s "$tmp/out" ]
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
run "$tmp/input" "$(pin "$tmp/input")" 1 truncated-record
[ ! -s "$tmp/out" ]
printf 'D\000\000True\000' >"$tmp/input"
run "$tmp/input" "$(pin "$tmp/input")" 1 missing-id
[ ! -s "$tmp/out" ]
echo 'Archive coverage controls passed.'

# The full source inventory can take appreciably longer than controls.
# Keep the original external identities of both the input and open list.
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d3b1cefe8b90fcc3873f618a6dc7d7dd2acf606b2ca2f4f20e39d9efb41a48c4 ]
    grep -q '^total 2804 .* open 969$' "$tmp/out"
    echo 'Matched the ordered list of 969 open Norito statements.'
fi
