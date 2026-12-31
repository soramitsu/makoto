#!/bin/sh
# Exercise guarded forward reasoning on pinned declaration inputs.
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
    "$derive" archive-coverage-v5 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

inductive m_data.T_Kind where
  | v_Small | v_Medium | v_Large
deriving DecidableEq

structure m_data.T_Pair where
  f_a : Int
  f_b : Int
deriving DecidableEq

def m_data.sf_positive (x0_n : Int) : Prop :=
  x0_n > (0 : Int)

def m_data.sf_nonnegative (x0_n : Int) : Prop :=
  x0_n ≥ (0 : Int)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
enum_check() {
    claim "$1" "$2" "∀ (x0_kind : MakotoPkg.m_data.T_Kind) (x0_stride : Int),
  (h1 : x0_stride = (match x0_kind with | MakotoPkg.m_data.T_Kind.v_Small => (1 : Int) | MakotoPkg.m_data.T_Kind.v_Medium => ($3 : Int) | MakotoPkg.m_data.T_Kind.v_Large => (9 : Int))) →
  $4"
}
enum_check 0 nonzero 2 'x0_stride ≠ (0 : Int)'
grep -q ' forward 1 ' "$tmp/out"
enum_check 3 zero 0 'x0_stride ≠ (0 : Int)'
enum_check 0 maximum 9 'x0_stride ≤ (9 : Int)'
enum_check 3 changed-maximum 10 'x0_stride ≤ (9 : Int)'
enum_check 3 changed-minimum 1 '(1 : Int) < x0_stride'
claim 3 missing-arm '∀ (x0_kind : MakotoPkg.m_data.T_Kind) (x0_stride : Int),
  (h1 : x0_stride = (match x0_kind with | MakotoPkg.m_data.T_Kind.v_Small => (1 : Int) | MakotoPkg.m_data.T_Kind.v_Large => (9 : Int))) →
  x0_stride ≠ (0 : Int)'
prefix='∀ (x0_before : MakotoPkg.m_data.T_Pair) (x0_after : MakotoPkg.m_data.T_Pair) (x0_n : Int),
  (h1 : x0_after = ({ x0_before with f_b := x0_n })) →
  '
claim 0 changed-field "$prefix"'x0_after.f_b = x0_n'
claim 0 preserved-field "$prefix"'x0_after.f_a = x0_before.f_a'
claim 3 wrong-field "$prefix"'x0_after.f_a = x0_n'
claim 3 ignored-update "$prefix"'x0_after.f_b = x0_before.f_b'
claim 3 second-field '∀ (x0_before : MakotoPkg.m_data.T_Pair) (x0_after : MakotoPkg.m_data.T_Pair) (x0_n : Int),
  (h1 : x0_after = ({ x0_before with f_b := x0_n, f_a := x0_n })) →
  x0_after.f_a = x0_before.f_a'
prefix='∀ (x0_data : List Int),
  (h1 : (Makoto.Seq.len x0_data) = (3 : Int)) →
  '
claim 0 subrange "$prefix"'(Makoto.Seq.len (Makoto.Seq.subrange x0_data (1 : Int) (3 : Int))) = (2 : Int)'
claim 3 start "$prefix"'(Makoto.Seq.len (Makoto.Seq.subrange x0_data (1 : Int) (3 : Int))) = (3 : Int)'
claim 3 clipped "$prefix"'(Makoto.Seq.len (Makoto.Seq.subrange x0_data (0 : Int) (4 : Int))) = (4 : Int)'
claim 3 reversed "$prefix"'(Makoto.Seq.len (Makoto.Seq.subrange x0_data (2 : Int) (1 : Int))) = (-1 : Int)'
claim 3 negative-start "$prefix"'(Makoto.Seq.len (Makoto.Seq.subrange x0_data (-1 : Int) (1 : Int))) = (2 : Int)'
prefix='∀ (x0_n : Int) (x0_t : Option Int) (x0_other : Option Int),
  (h1 : match x0_t with | some b0_n => (b0_n > (0 : Int)) | none => True) →
  '
claim 0 some "$prefix"'(h2 : x0_t = (some x0_n)) →
  x0_n > (0 : Int)'
claim 3 none "$prefix"'(h2 : x0_t = (none : Option Int)) →
  x0_n > (0 : Int)'
claim 3 mismatch "$prefix"'(h2 : x0_other = (some x0_n)) →
  x0_n > (0 : Int)'
claim 0 premise '∀ (x0_n : Int),
  (h1 : MakotoPkg.m_data.sf_positive x0_n) →
  x0_n > (0 : Int)'
claim 3 changed-premise '∀ (x0_n : Int),
  (h1 : MakotoPkg.m_data.sf_nonnegative x0_n) →
  x0_n > (0 : Int)'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Forward reasoning controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8430ace25a940894b40d36da67c595b29d9d8c4f192171e68bbbc9a9b8e7e4e4 ]
    grep -q '^total 2804 .* open 681$' "$tmp/out"
    echo 'Matched the ordered list of 681 open Norito statements.'
fi
