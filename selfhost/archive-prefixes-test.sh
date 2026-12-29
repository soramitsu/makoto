#!/bin/sh
# Equality of slices requires the full observed range and both endpoint bounds.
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
    "$derive" archive-coverage-v25 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* prefixes 1 open 0$' "$tmp/out"
    fi
}
defs='namespace MakotoPkg

end MakotoPkg
'
claim 0 empty '∀ (x0_a : List Int) (x0_b : List Int) (x0_i : Int),
  (h1 : x0_i = (0 : Int)) →
  (Makoto.Seq.subrange x0_a (0 : Int) x0_i) = (Makoto.Seq.subrange x0_b (0 : Int) x0_i)'
prefix='(Makoto.Seq.subrange x0_a (0 : Int) x0_i) = (Makoto.Seq.subrange x0_b (0 : Int) x0_i)'
prior="∀ (x0_a : List Int) (x0_b : List Int) (x0_c : List Int) (x0_i : Int) (x0_j : Int) (t0_0 : Int) (x1_a : List Int) (x1_i : Int),
  (h1 : (0 : Int) ≤ x0_i) →
  (h2 : x0_i < (Makoto.Seq.len x0_a)) →
  (h3 : x0_i < (Makoto.Seq.len x0_b)) →
  (h4 : $prefix) →
  (h5 : x0_j = x0_i) →
  (h6 : t0_0 = (Makoto.Seq.get x0_b x0_j)) →
  (h7 : x1_a = (Makoto.Seq.update x0_a x0_i t0_0)) →
  (h8 : x1_i = (x0_i + (1 : Int))) →
  (Makoto.Seq.subrange x1_a (0 : Int) x1_i) = (Makoto.Seq.subrange x0_b (0 : Int) x1_i)"
claim 0 extend "$prior"
change() {
    claim 3 "$1" "$(printf '%s\n' "$2" | sed "$3")"
}
change missing-prefix "$prior" '/h4 :/s/: .* →/: True) →/'
change wrong-source "$prior" '/h6 :/s/get x0_b/get x0_c/'
change wrong-store "$prior" '/h7 :/s/x0_i t0_0/(0 : Int) t0_0/'
change other-index "$prior" '/h5 :/s/= x0_i/= (0 : Int)/'
change two-steps "$prior" '/h8 :/s/(1 : Int)/(2 : Int)/'
change short-left "$prior" '/h2 :/s/ < / ≤ /'
change short-right "$prior" '/h3 :/s/ < / ≤ /'
change shifted-low "$prior" "\$s/x1_a (0 : Int)/x1_a (1 : Int)/"
change shifted-high "$prior" "\$s/x0_b (0 : Int) x1_i/x0_b (0 : Int) x0_i/"
change conditional-prefix "$prior" '/h4 :/s/h4 : /h4 : False → /'
pointwise='∀ (x0_a : List Int) (x0_b : List Int) (x0_at : Int) (x0_count : Int) (x0_n : Int),
  (h1 : (0 : Int) ≤ x0_at) →
  (h2 : (0 : Int) ≤ x0_count) →
  (h3 : (x0_at + x0_count) ≤ (Makoto.Seq.len x0_a)) →
  (h4 : x0_count ≤ (Makoto.Seq.len x0_b)) →
  (h5 : x0_count ≤ x0_n) →
  (h6 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < x0_n)) → ((Makoto.Seq.get x0_a (x0_at + b0_j)) = (Makoto.Seq.get x0_b b0_j))) →
  (Makoto.Seq.subrange x0_a x0_at (x0_at + x0_count)) = (Makoto.Seq.subrange x0_b (0 : Int) x0_count)'
claim 0 pointwise "$pointwise"
change wrong-offset "$pointwise" '/h6 :/s/x0_at +/(1 : Int) +/'
change wrong-limit "$pointwise" '/h5 :/s/x0_count ≤ x0_n/x0_count ≥ x0_n/'
change wrong-read "$pointwise" '/h6 :/s/get x0_b b0_j/get x0_b (0 : Int)/'
change partial-range "$pointwise" '/h6 :/s/(0 : Int)/(1 : Int)/'
change shorter "$pointwise" '/h4 :/s/ ≤ / ≥ /'
change whole-list "$pointwise" "\$s/= (Makoto.Seq.subrange x0_b .*\$/= x0_b/"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Slice equality controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = f3768c2326fcb4d36c58eff3ef03a74c6db45b595ac3a82593aacbc496f72d54 ]
    grep -q '^total 2804 .* open 442$' "$tmp/out"
    echo 'Matched the ordered list of 442 open Norito statements.'
fi
