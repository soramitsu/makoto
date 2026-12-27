#!/bin/sh
# Extending a checked interval needs the new element and every earlier observation.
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
    "$derive" archive-coverage-v19 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_cell (x0_data : List Int) (x0_i : Int) : Int :=
  (Makoto.Seq.get x0_data x0_i)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* growing 1 open 0$' "$tmp/out"
    fi
}
base='∀ b2_i : Int, (((0 : Int) ≤ b2_i) ∧ (b2_i < x0_n)) → ((Makoto.Seq.get x0_data ((6 : Int) + b2_i)) = (MakotoPkg.m_sample.sf_cell x0_source b2_i))'
room='((6 : Int) + x0_n) < (Makoto.Seq.len x0_data)'
step='x1_n = (x0_n + (1 : Int))'
wrong='x1_n = (x0_n + (2 : Int))'
expand() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x0_source : List Int) (x1_data : List Int) (x0_n : Int) (x1_n : Int) (t0_0 : Int),
  (h1 : (0 : Int) ≤ x0_n) →
  (h2 : $3) →
  (h3 : $4) →
  (h4 : $5) →
  (h5 : t0_0 = (MakotoPkg.m_sample.sf_cell x0_source $6)) →
  (h6 : x1_data = (Makoto.Seq.update x0_data ((6 : Int) + $7) t0_0)) →
  ∀ b3_j : Int, (((0 : Int) ≤ b3_j) ∧ (b3_j < x1_n)) → ((Makoto.Seq.get x1_data ((6 : Int) + b3_j)) = (MakotoPkg.m_sample.sf_cell x0_source b3_j))"
}
expand 0 store "$base" "$room" "$step" x0_n x0_n
expand 3 missing-base True "$room" "$step" x0_n x0_n
expand 3 missing-bound "$base" True "$step" x0_n x0_n
expand 3 two-elements "$base" "$room" "$wrong" x0_n x0_n
expand 3 wrong-value "$base" "$room" "$step" x1_n x0_n
expand 3 wrong-index "$base" "$room" "$step" x0_n x1_n
expand 3 weak-base "(($base) ∨ True)" "$room" "$step" x0_n x0_n
observe() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x0_source : List Int) (x0_n : Int) (x1_n : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int),
  (h1 : (0 : Int) ≤ x0_n) →
  (h2 : $3) →
  (h3 : $4) →
  (h8 : t3_0 = ((6 : Int) + $5)) →
  (h4 : t0_0 = (Makoto.Seq.get x0_data t3_0)) →
  (h5 : t1_0 = (MakotoPkg.m_sample.sf_cell x0_source $6)) →
  (h6 : t2_0 = (decide (t0_0 ≠ t1_0))) →
  (h7 : $7) →
  ∀ b3_j : Int, (((0 : Int) ≤ b3_j) ∧ (b3_j < x1_n)) → ((Makoto.Seq.get x0_data ((6 : Int) + b3_j)) = (MakotoPkg.m_sample.sf_cell x0_source b3_j))"
}
same='t2_0 = false'
observe 0 read "$base" "$step" x0_n x0_n "$same"
observe 3 no-observation "$base" "$step" x0_n x0_n True
observe 3 unequal "$base" "$step" x0_n x0_n 't2_0 = true'
observe 3 wrong-read "$base" "$step" x1_n x0_n "$same"
observe 3 wrong-source "$base" "$step" x0_n x1_n "$same"
observe 3 wrong-limit "$base" "$wrong" x0_n x0_n "$same"
observe 3 negative-base "(¬($base))" "$step" x0_n x0_n "$same"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Growing interval controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8f4b7dc2e1a6f91abd53c0c2269c712110f843cb7d616511f10685b4ae6a3e68 ]
    grep -q '^total 2804 .* open 483$' "$tmp/out"
    echo 'Matched the ordered list of 483 open Norito statements.'
fi
