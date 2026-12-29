#!/bin/sh
# A guarded universal may cross only disjoint writes and requires the original guard.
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
    "$derive" archive-coverage-v18 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* regions 1 open 0$' "$tmp/out"
    fi
}
base='∀ b2_i : Int, (((0 : Int) ≤ b2_i) ∧ (b2_i < (4 : Int))) → ((Makoto.Seq.get x0_data b2_i) = (3 : Int))'
five='x1_data = (Makoto.Seq.update x0_data (5 : Int) (6 : Int))'
three='x1_data = (Makoto.Seq.update x0_data (3 : Int) (6 : Int))'
old='(Makoto.Seq.get x0_data b3_j)'
region() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x1_data : List Int) (x2_data : List Int),
  (h1 : $3) →
  (h2 : $4) →
  (h3 : x2_data = (Makoto.Seq.update x1_data (7 : Int) (1 : Int))) →
  ∀ b3_j : Int, (((0 : Int) ≤ b3_j) ∧ (b3_j < ($5 : Int))) → ((Makoto.Seq.get x2_data b3_j) = $6)"
}
region 0 disjoint "$base" "$five" 4 '(3 : Int)'
region 0 reflexive True "$five" 4 "$old"
region 3 collision "$base" "$three" 4 '(3 : Int)'
region 3 overlap True "$three" 4 "$old"
region 3 missing True "$five" 4 '(3 : Int)'
region 3 larger "$base" "$five" 5 '(3 : Int)'
region 3 changed-right "$base" "$five" 4 '(4 : Int)'
region 3 changed-index True "$five" 4 '(Makoto.Seq.get x0_data (1 : Int))'
region 3 negative "(¬($base))" "$five" 4 '(3 : Int)'
region 3 conditional "(False → ($base))" "$five" 4 '(3 : Int)'
region 3 hidden-update True "(($five) ∨ True)" 4 "$old"
region 3 wrong-array "$base" 'x1_data = x2_data' 4 '(3 : Int)'
region 3 probe-capture "(∀ freeProbe : Int, True)" "$five" 4 "$old"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Region controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5a58e6791cafa4f16779f02533c4703b1ac5d78370288ab9a2784d14d8a48408 ]
    grep -q '^total 2804 .* open 489$' "$tmp/out"
    echo 'Matched the ordered list of 489 open Norito statements.'
fi
