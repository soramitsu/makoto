#!/bin/sh
# Prove a uniform interval at entry, after one read or update and after a disjoint store.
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
    "$derive" archive-coverage-v45 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* padding 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_fill (x0_list : List Int) (x0_end : Int) : Prop :=
  (((1 : Int) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_list))) ∧ (∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < x0_end)) → ((Makoto.Seq.get x0_list b0_i) = (7 : Int)))

end MakotoPkg
'
defs=$base
header='∀ (x0_tag : Option Int) (x0_list : List Int) (x1_list : List Int) (x0_i : Int) (x1_i : Int) (x0_k : Int) (t0_0 : Int),
  '
entry="$header(h0 : x0_tag = (none : Option Int)) →
  (h1 : x0_i = (1 : Int)) →
  (h2 : x0_i ≤ (Makoto.Seq.len x0_list)) →
  MakotoPkg.m_test.sf_fill x0_list x0_i"
prior="$header(h1 : MakotoPkg.m_test.sf_fill x0_list x0_i) →
  "
step="$prior(h2 : x0_i < (Makoto.Seq.len x0_list)) →
  (h3 : x1_i = (x0_i + (1 : Int))) →
  "
store="$step(h4 : x1_list = (Makoto.Seq.update x0_list x0_i (7 : Int))) →
  MakotoPkg.m_test.sf_fill x1_list x1_i"
read="$step(h4 : t0_0 = (Makoto.Seq.get x0_list x0_i)) →
  (h5 : t0_0 = (7 : Int)) →
  MakotoPkg.m_test.sf_fill x0_list x1_i"
after="$prior(h2 : x0_k ≥ x0_i) →
  (h3 : x1_list = (Makoto.Seq.update x0_list x0_k (9 : Int))) →
  MakotoPkg.m_test.sf_fill x1_list x0_i"
claim 0 entry "$entry"
claim 0 store "$store"
claim 0 read "$read"
claim 0 disjoint "$after"
claim 3 short-list "$(printf '%s' "$entry" | sed '/(h2 :/d')"
claim 3 different-lower "$(printf '%s' "$entry" | sed 's/(1 : Int)/(0 : Int)/')"
claim 3 no-prior "$(printf '%s' "$store" | sed '/(h1 :/d')"
claim 3 guarded-prior "$(printf '%s' "$read" | sed 's/h1 : /h1 : (false = true) → /')"
claim 3 no-space "$(printf '%s' "$store" | sed 's/x0_i </x0_i ≤/')"
claim 3 wrong-value "$(printf '%s' "$store" | sed 's/(7 : Int)/(8 : Int)/')"
claim 3 wrong-position "$(printf '%s' "$read" | sed 's/get x0_list x0_i/get x0_list x0_k/')"
claim 3 wrong-list "$(printf '%s' "$read" | sed 's/get x0_list/get x1_list/')"
claim 3 wrong-step "$(printf '%s' "$read" | sed 's/+ (1 : Int)/+ (2 : Int)/')"
claim 3 overlap "$(printf '%s' "$after" | sed 's/x0_k ≥ x0_i/x0_k < x0_i/')"
defs=$(printf '%s' "$base" | sed 's/b0_i < x0_end/b0_i ≤ x0_end/')
defs="$defs
"
claim 3 inclusive "$entry"
defs=$(printf '%s' "$base" | sed 's/get x0_list b0_i/get x0_list x0_end/')
defs="$defs
"
claim 3 wrong-definition "$store"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Uniform interval controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 96975f2ce62c35bbcb04635440c99230525ceb0920c1cad07300ae347a887f9e ]
    grep -q '^total 2804 .* open 297$' "$tmp/out"
    echo 'Matched the ordered list of 297 open Norito statements.'
fi
