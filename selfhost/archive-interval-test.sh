#!/bin/sh
# Prove complete outside-interval equality, checking each update and the full predicate body.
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
    "$derive" archive-coverage-v20 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_range (x0_before : List Int) (x0_after : List Int) (x0_low : Int) (x0_high : Int) : Prop :=
  ((((0 : Int) ≤ x0_low) ∧ ((x0_low ≤ x0_high) ∧ (x0_high ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b7_k : Int, (((0 : Int) ≤ b7_k) ∧ (b7_k < (Makoto.Seq.len x0_before))) → (((b7_k < x0_low) ∨ (b7_k ≥ x0_high)) → ((Makoto.Seq.get x0_after b7_k) = (Makoto.Seq.get x0_before b7_k))))

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    elif [ "$2" = preserved ]; then
        grep -q '^total 1 .* open 0$' "$tmp/out"
    else
        grep -q '^total 1 .* intervals 1 open 0$' "$tmp/out"
    fi
}
range=MakotoPkg.m_sample.sf_range
base="$range x0_data x1_data (1 : Int) (2 : Int)"
bound='(4 : Int) ≤ (Makoto.Seq.len x0_data)'
chain() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x1_data : List Int) (x2_data : List Int),
  (h1 : $3) →
  (h2 : $4) →
  (h3 : x2_data = (Makoto.Seq.update x1_data ($5 : Int) (8 : Int))) →
  $range x0_data x2_data ($6 : Int) ($7 : Int)"
}
chain 0 extend "$base" "$bound" 2 1 3
chain 0 contain "$base" "$bound" 1 0 4
chain 3 missing True "$bound" 2 1 3
chain 3 too-short "$base" True 2 1 3
chain 3 lost-first "$base" "$bound" 2 2 3
chain 3 lost-last "$base" "$bound" 1 0 1
chain 3 upper-write "$base" "$bound" 3 1 3
chain 3 lower-write "$base" "$bound" 0 1 3
chain 3 negative-origin "$base" "$bound" 1 -1 3
chain 3 disjunction "(($base) ∨ True)" "$bound" 2 1 3
chain 3 implication "(False → ($base))" "$bound" 2 1 3
suffix() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x1_data : List Int) (x0_n : Int),
  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_data))) →
  (h2 : $3) →
  (h3 : ∀ b2_i : Int, (($4 ≤ b2_i) ∧ (b2_i < (Makoto.Seq.len x1_data))) → ((Makoto.Seq.get x1_data b2_i) = (Makoto.Seq.get x0_data $5))) →
  $range x0_data x1_data (0 : Int) x0_n"
}
equal='(Makoto.Seq.len x0_data) = (Makoto.Seq.len x1_data)'
suffix 0 preserved "$equal" x0_n b2_i
suffix 3 length True x0_n b2_i
suffix 3 gap "$equal" '(x0_n + (1 : Int))' b2_i
suffix 3 other-index "$equal" x0_n x0_n
original=$defs
change() {
    defs=$(printf '%s' "$original" | sed "$1")
    defs="$defs
"
    [ "$original" != "$defs" ]
}
change 's/b7_k ≥ x0_high/b7_k ≥ x0_low/'
chain 3 changed-high "$base" "$bound" 2 1 3
change 's/x0_after b7_k/x0_before b7_k/'
chain 3 changed-list "$base" "$bound" 2 1 3
change 's/x0_high : Int/x0_high : Bool/'
chain 3 wrong-carrier "$base" "$bound" 2 1 3
change 's/namespace MakotoPkg/namespace Other/'
chain 3 wrong-namespace "$base" "$bound" 2 1 3
defs="$original$original"
chain 3 duplicate "$base" "$bound" 2 1 3
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Frame interval controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 4751927733dfcf71c72399100bd7f8c3cd8f3d761c7d77d22f422d3650d9e907 ]
    grep -q '^total 2804 .* open 476$' "$tmp/out"
    echo 'Matched the ordered list of 476 open Norito statements.'
fi
