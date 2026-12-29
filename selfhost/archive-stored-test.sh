#!/bin/sh
# Read a concrete list element through an in-bounds update and a disjoint write.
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
    "$derive" archive-coverage-v17 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_observed (x0_cells : List Int) : Prop :=
  (Makoto.Seq.get x0_cells (1 : Int)) = (3 : Int)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* stored 1 open 0$' "$tmp/out"
    fi
}
observed='(MakotoPkg.m_sample.sf_observed x2_cells)'
bound='t0_0 < (Makoto.Seq.len x0_cells)'
earlier='x1_cells = (Makoto.Seq.update x0_cells t0_0 (8 : Int))'
later='x2_cells = (Makoto.Seq.update x1_cells t1_0 (3 : Int))'
check_store() {
    claim "$1" "$2" "∀ (x0_cells : List Int) (x1_cells : List Int) (x2_cells : List Int) (t0_0 : Int) (t1_0 : Int) (cr0 : Option Int) (cr1 : Option Int) (t2_0 : Option Int),
  (h1 : t0_0 = $3) →
  (h2 : $4) →
  (h3 : $5) →
  (h4 : t1_0 = $6) →
  (h5 : t1_0 < (Makoto.Seq.len x1_cells)) →
  (h6 : $7) →
  (h7 : match cr0 with | some b0_x => $8 | none => True) →
  (h8 : t2_0 = $9) →
  t2_0 = (none : Option Int)"
}
one='(1 : Int)'
two='(2 : Int)'
check_store 0 disjoint "$one" "$bound" "$earlier" "$two" "$later" "$observed" cr0
check_store 0 alias "$one" "$bound" "$earlier" "$two" 'x2_cells = x1_cells' "$observed" cr0
check_store 3 no-bound "$one" True "$earlier" "$two" "$later" "$observed" cr0
check_store 3 mismatched-bound "$one" 't1_0 < (Makoto.Seq.len x0_cells)' "$earlier" "$two" "$later" "$observed" cr0
check_store 3 overwritten "$one" "$bound" "$earlier" "$one" "$later" "$observed" cr0
check_store 3 different-index "$two" "$bound" "$earlier" "$two" "$later" "$observed" cr0
check_store 3 negative '(-1 : Int)' "$bound" "$earlier" "$two" "$later" "$observed" cr0
check_store 3 negative-polarity "$one" "$bound" "$earlier" "$two" "$later" "(¬$observed)" cr0
check_store 3 some-guard "$one" "$bound" "$earlier" "$two" "$later" "(False → $observed)" cr0
check_store 3 disjunction "$one" "$bound" "$earlier" "$two" "$later" "($observed ∨ (b0_x = (1 : Int)))" cr0
check_store 3 wrong-option "$one" "$bound" "$earlier" "$two" "$later" "$observed" cr1
check_store 3 nested-guard "$one" "$bound" "$earlier" "$two" "$later" "(∀ x2_cells : List Int, (False → $observed))" cr0
check_store 3 weak-bound "$one" "($bound) ∨ True" "$earlier" "$two" "$later" "$observed" cr0
base=$defs
defs="$base$base"
check_store 3 duplicate "$one" "$bound" "$earlier" "$two" "$later" "$observed" cr0
defs=$(printf '%s' "$base" | sed 's/= (3 : Int)/= (8 : Int)/')
defs="$defs
"
check_store 3 changed-value "$one" "$bound" "$earlier" "$two" "$later" "$observed" cr0
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Stored observation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 17ce824369cbf27c323547873c5706f4b5e620701d5c8687750eb7587127e29e ]
    grep -q '^total 2804 .* open 506$' "$tmp/out"
    echo 'Matched the ordered list of 506 open Norito statements.'
fi
