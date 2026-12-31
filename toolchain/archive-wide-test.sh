#!/bin/sh
# Check every match arm, bounded index, carry and explicit reduction.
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
    "$derive" archive-coverage-v34 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* wide 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Low | v_High
deriving DecidableEq

def m_sample.sf_choose (x0_flag : MakotoPkg.m_sample.T_Mode) : Int :=
  match x0_flag with | MakotoPkg.m_sample.T_Mode.v_Low => (1 : Int) | MakotoPkg.m_sample.T_Mode.v_High => (2 : Int)

def m_sample.sf_wrapped (x0_n : Int) : Int :=
  (x0_n * x0_n) % (18446744073709551616 : Int)

def m_sample.sf_restore (x0_n : Int) : Int :=
  (x0_n + (1 : Int)) - (1 : Int)

def m_sample.sf_series (x0_data : List Int) : Prop :=
  ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b0_i) = (b0_i + (1 : Int)))

end MakotoPkg
'
defs=$base
product='(MakotoPkg.m_sample.sf_wrapped (18446744073709551615 : Int)) = (1 : Int)'
carry='(MakotoPkg.m_sample.sf_restore (18446744073709551615 : Int)) = (18446744073709551615 : Int)'
choice='(MakotoPkg.m_sample.sf_choose MakotoPkg.m_sample.T_Mode.v_Low) = (1 : Int)'
series='MakotoPkg.m_sample.sf_series ([(1 : Int), (2 : Int), (3 : Int)] : List Int)'
claim 0 wrapped "$product"
claim 0 carry "($carry) ∧ ($product)"
claim 0 constructors "($choice) ∧ ($product)"
claim 0 complete-range "($series) ↔ ($product)"
claim 0 implication "((false = true) → (¬($product))) ∧ (($series) ∧ ($product))"
claim 3 free-name 'x0_value = ([(1 : Int)] : List Int)'
claim 3 changed-product "¬($product)"
claim 3 changed-carry "¬($carry)"
claim 3 changed-constructor "$(printf '%s' "($choice) ∧ ($product)" | sed 's/v_Low/v_High/')"
claim 3 undeclared "$(printf '%s' "($choice) ∧ ($product)" | sed 's/v_Low/v_Other/')"
claim 3 middle "$(printf '%s' "($series) ↔ ($product)" | sed 's/(2 : Int)/(1 : Int)/')"
claim 3 last "$(printf '%s' "($series) ↔ ($product)" | sed 's/(3 : Int)/(1 : Int)/')"
claim 3 wrong-antecedent "((true = true) → (¬($product))) ∧ ($series)"
defs=$(printf '%s\n' "$base" | sed 's/ % (18446744073709551616 : Int)//')
defs="$defs
"
claim 3 unconsumed-product "$product"
defs=$(printf '%s\n' "$base" | sed 's/ % (18446744073709551616 : Int)/ % (18446744073709551615 : Int)/')
defs="$defs
"
claim 3 wrong-modulus "$product"
defs=$(printf '%s\n' "$base" | sed 's/ | MakotoPkg.m_sample.T_Mode.v_High => (2 : Int)//')
defs="$defs
"
claim 3 missing-arm "($choice) ∧ ($product)"
defs=$(printf '%s\n' "$base" | sed 's/v_High =>/v_Low =>/')
defs="$defs
"
claim 3 duplicate-arm "($choice) ∧ ($product)"
defs=$(printf '%s\n' "$base" | sed 's/≤ b0_i/< b0_i/')
defs="$defs
"
claim 3 changed-interval "($series) ↔ ($product)"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Wide evaluation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d86ab38085451e8f3fb036ef109aaf0995949248fa67f5270c521a668a8622e9 ]
    grep -q '^total 2804 .* open 362$' "$tmp/out"
    echo 'Matched the ordered list of 362 open Norito statements.'
fi
