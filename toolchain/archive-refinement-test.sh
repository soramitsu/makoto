#!/bin/sh
# Bound every result branch of a pinned expression.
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
    "$derive" archive-coverage-v8 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_small (x0_t : Int) : Int :=
  Makoto.bxor (8 : Nat) false x0_t (15 : Int)

def m_sample.sf_large (x0_t : Int) : Int :=
  Makoto.bxor (16 : Nat) false x0_t (15 : Int)

def m_sample.sf_complement (x0_t : Int) : Int :=
  (255 : Int) - (MakotoPkg.m_sample.sf_small x0_t)

def m_sample.sf_below (x0_t : Int) : Int :=
  (254 : Int) - (MakotoPkg.m_sample.sf_small x0_t)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#d.refinement.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.refinement.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
both() {
    claim "$1" "$2" "∀ (x0_n : Int),
  ((0 : Int) ≤ (if x0_n = (0 : Int) then $3 else $4)) ∧ ((if x0_n = (0 : Int) then $3 else $4) ≤ ($5 : Int))"
}
both 0 unsigned '(0 : Int)' '(Makoto.bor (8 : Nat) false x0_n (3 : Int))' 255
grep -q ' forms 1 ' "$tmp/out"
both 3 signed '(0 : Int)' '(Makoto.bor (8 : Nat) true x0_n (3 : Int))' 255
both 3 wider '(0 : Int)' '(Makoto.bor (16 : Nat) false x0_n (3 : Int))' 255
both 3 first-false '(256 : Int)' '(Makoto.bor (8 : Nat) false x0_n (3 : Int))' 255
both 0 bounded-remainder '(127 : Int)' '(x0_n % (128 : Int))' 127
both 3 remainder-too-high '(127 : Int)' '(x0_n % (129 : Int))' 127
both 3 zero-modulus '(127 : Int)' '(x0_n % (0 : Int))' 127
both 0 complement '(0 : Int)' '(MakotoPkg.m_sample.sf_complement x0_n)' 255
both 3 complement-negative '(0 : Int)' '(MakotoPkg.m_sample.sf_below x0_n)' 255
both 3 unknown-callee '(0 : Int)' '(MakotoPkg.m_sample.sf_other x0_n)' 255
both 3 callee-width '(0 : Int)' '(MakotoPkg.m_sample.sf_large x0_n)' 255
elements() {
    data="([x0_a % ($3 : Int), x0_b % ($4 : Int)] : List Int)"
    claim "$1" "$2" "∀ (x0_a : Int) (x0_b : Int),
  ((Makoto.Seq.len $data) = ($5 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < ($5 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get $data w0)) ∧ ((Makoto.Seq.get $data w0) ≤ ($6 : Int)))))"
}
elements 0 literal-list 256 128 2 255
grep -q ' forms 1 ' "$tmp/out"
elements 3 head 257 128 2 255
elements 3 tail 128 257 2 255
elements 3 size 128 128 3 255
elements 3 one-too-small 256 256 2 254
elements 0 two-to-64 18446744073709551616 18446744073709551616 2 18446744073709551615
elements 3 upper-word 18446744073709551616 18446744073709551616 2 18446744073709551614
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Refinement controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = f640335200f6e9cdffe19a8e4fec6432d09e40acd935f7612f600cde948311d2 ]
    grep -q '^total 2804 .* open 634$' "$tmp/out"
    echo 'Matched the ordered list of 634 open Norito statements.'
fi
