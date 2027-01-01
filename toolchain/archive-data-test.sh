#!/bin/sh
# Run archive-coverage-test.sh separately to exercise the v1 rules.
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
    "$derive" archive-coverage-v2 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

structure m_data.T_Value where
  f_a : Int
  f_b : Int

def m_data.sf_first : MakotoPkg.m_data.T_Value :=
  ({ f_a := (4 : Int), f_b := (5 : Int) } : MakotoPkg.m_data.T_Value)

def m_data.sf_first_more : MakotoPkg.m_data.T_Value :=
  ({ f_a := (6 : Int), f_b := (7 : Int) } : MakotoPkg.m_data.T_Value)
'
claim() {
    printf '%s\000sample::goal#d.example.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.example.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
ranges() {
    list=$3
    claim "$1" "$2" "∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < $4) → (((0 : Int) ≤ (Makoto.Seq.get $list w0)) ∧ ((Makoto.Seq.get $list $5) ≤ $6)))"
}
two='([(3 : Int), (4 : Int)] : List Int)'
ranges 0 two "$two" '(2 : Int)' w0 '(4 : Int)'
ranges 3 wrong-last "$two" '(2 : Int)' w0 '(3 : Int)'
ranges 3 negative '([(-1 : Int), (0 : Int)] : List Int)' '(2 : Int)' w0 '(4 : Int)'
ranges 0 empty '([] : List Int)' '(0 : Int)' w0 '(0 : Int)'
ranges 0 repeated '(List.replicate (65535 : Nat) (127 : Int))' '(65535 : Int)' w0 '(127 : Int)'
ranges 3 repeated-too-high '(List.replicate (65535 : Nat) (128 : Int))' '(65535 : Int)' w0 '(127 : Int)'
ranges 3 changed-index "$two" '(1 : Int)' '(1 : Int)' '(3 : Int)'
ranges 0 updated "(Makoto.Seq.update $two (1 : Int) (6 : Int))" '(2 : Int)' w0 '(6 : Int)'
ranges 3 updated-wrong-bound "(Makoto.Seq.update $two (1 : Int) (6 : Int))" '(2 : Int)' w0 '(5 : Int)'
claim 0 first-field '(MakotoPkg.m_data.sf_first.f_a) = (4 : Int)'
grep -q ' concrete 1 ' "$tmp/out"
claim 3 different-field '(MakotoPkg.m_data.sf_first.f_b) = (4 : Int)'
claim 3 different-name '(MakotoPkg.m_data.sf_first_more.f_a) = (4 : Int)'
claim 0 field-inequality '¬((MakotoPkg.m_data.sf_first_more.f_a) = (4 : Int))'
claim 0 some '∀ w0 : Int, ((some (-7 : Int)) = (some w0)) → (((-8 : Int) ≤ w0) ∧ (w0 ≤ (0 : Int)))'
claim 3 some-false '∀ w0 : Int, ((some (-9 : Int)) = (some w0)) → (((-8 : Int) ≤ w0) ∧ (w0 ≤ (0 : Int)))'
claim 0 optional-arm 'match (some (4 : Int)) with | some b0_n => (b0_n = (4 : Int)) | none => ((0 : Int) = (1 : Int))'
claim 3 optional-arm-false 'match (some (4 : Int)) with | some b0_n => (b0_n = (5 : Int)) | none => ((0 : Int) = (0 : Int))'
claim 0 different-lists "¬($two = ([(3 : Int), (5 : Int)] : List Int))"
claim 3 same-list "¬($two = $two)"
claim 3 read-false "(Makoto.Seq.get $two (1 : Int)) = (3 : Int)"
claim 3 read-unknown "¬((Makoto.Seq.get $two (0 : Int)) = (3 : Int))"
claim 3 unsupported-negative '¬((MakotoPkg.m_data.sf_unknown.f_a) = (4 : Int))'
claim 3 incomplete-proof "((Makoto.Seq.len $two) = (2 : Int)) ∧ ((Makoto.Seq.get $two (1 : Int)) = (3 : Int))"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Concrete archive controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = f4a45d715ce757bdce9b025dd4276e6d862569a4a45a464984fafa8496ec6b51 ]
    grep -q '^total 2804 .* open 793$' "$tmp/out"
    echo 'Matched the ordered list of 793 open Norito statements.'
fi
