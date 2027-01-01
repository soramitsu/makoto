#!/bin/sh
# Check complete enum tables and constructor projections.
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
    "$derive" archive-coverage-v11 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

inductive m_sample.T_Size where
  | v_L | v_M | v_S
deriving DecidableEq

inductive m_sample.T_Different where
  | v_L | v_M | v_S
deriving DecidableEq

structure m_sample.T_Item where
  f_size : MakotoPkg.m_sample.T_Size
  f_data : List Int
  f_count : Int
deriving DecidableEq

def m_sample.sf_amount (x0_size : MakotoPkg.m_sample.T_Size) : Int :=
  match x0_size with | MakotoPkg.m_sample.T_Size.v_L => (4 : Int) | MakotoPkg.m_sample.T_Size.v_M => (2 : Int) | MakotoPkg.m_sample.T_Size.v_S => (1 : Int)

def m_sample.sf_item (x2_choice : MakotoPkg.m_sample.T_Size) : MakotoPkg.m_sample.T_Item :=
  ({ f_size := x2_choice, f_data := match x2_choice with | MakotoPkg.m_sample.T_Size.v_L => ([(6 : Int), (4 : Int)] : List Int) | MakotoPkg.m_sample.T_Size.v_M => ([(5 : Int)] : List Int) | MakotoPkg.m_sample.T_Size.v_S => ([] : List Int), f_count := (0 : Int) } : MakotoPkg.m_sample.T_Item)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#d.example.2\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.example.2' "$tmp/out"
    else
        grep -q '^total 1 .* tables 1 open 0$' "$tmp/out"
    fi
}
base=$defs
amount=MakotoPkg.m_sample.sf_amount
item=MakotoPkg.m_sample.sf_item
tag=MakotoPkg.m_sample.T_Size
large=$tag.v_L
medium=$tag.v_M
small=$tag.v_S
size_test() {
    claim "$1" "$2" "($amount $3) = ($4 : Int)"
}
size_test 0 first "$large" 4
size_test 0 middle "$medium" 2
size_test 0 last "$small" 1
size_test 3 wrong-first "$large" 2
size_test 3 wrong-last "$small" 4
size_test 3 unknown "$tag.v_X" 2
size_test 3 cross-sort MakotoPkg.m_sample.T_Different.v_L 4
length_test() {
    claim "$1" "$2" "(Makoto.Seq.len (($item $3).f_data)) = ($4 : Int)"
}
length_test 0 data-two "$large" 2
length_test 0 data-one "$medium" 1
length_test 0 data-empty "$small" 0
length_test 3 wrong-data "$medium" 2
length_test 3 wrong-size "$small" 1
claim 0 field "(($item $large).f_count) = (0 : Int)"
claim 3 wrong-field "(($item $large).f_count) = (1 : Int)"
claim 0 discriminator "¬(($item $large) = ($item $medium))"
claim 3 mixed "($item $large) = ($item $medium)"
claim 3 identical "¬(($item $large) = ($item $large))"
claim 0 nested "match (some (3 : Int)) with | some b0_k => (∀ i0 : Int, (((0 : Int) ≤ i0) ∧ (i0 < b0_k)) → (i0 < (3 : Int))) | none => False"
claim 3 nested-false "match (some (3 : Int)) with | some b0_k => (∀ i0 : Int, (((0 : Int) ≤ i0) ∧ (i0 < b0_k)) → (i0 < (2 : Int))) | none => False"
claim 3 shadow "match (some (3 : Int)) with | some b0_k => (∀ b0_k : Int, (((0 : Int) ≤ b0_k) ∧ (b0_k < (4 : Int))) → (b0_k = (3 : Int))) | none => False"
change() {
    defs=$(printf '%s' "$base" | sed "$1")
    defs="$defs
"
    [ "$base" != "$defs" ]
}
change 's/v_M => (2 : Int)/v_M => (3 : Int)/'
size_test 3 mutated "$medium" 2
size_test 0 changed-number "$medium" 3
change 's/ | MakotoPkg.m_sample.T_Size.v_S => (1 : Int)//'
size_test 3 incomplete "$large" 4
change 's/v_M => (2 : Int)/v_L => (2 : Int)/'
size_test 3 duplicate "$small" 1
change 's/v_L => (4 : Int)/v_M => (4 : Int)/'
size_test 3 ambiguous "$medium" 4
change 's/v_M | v_S/v_M | v_M/'
size_test 3 missing-tag "$large" 4
change 's/match x0_size/match x1_size/'
size_test 3 wrong-parameter "$large" 4
change 's/match x2_choice/match x3_choice/'
length_test 3 record-parameter "$large" 2
change 's/f_data : List Int/f_data : Int/'
length_test 3 field-type "$large" 2
change 's/f_data : List Int/f_other : List Int/'
length_test 3 missing-field "$large" 2
change 's/) : MakotoPkg.m_sample.T_Item :=/) : MakotoPkg.m_sample.T_Other :=/'
length_test 3 result-type "$large" 2
change 's/v_S => (\[\] : List Int)/v_S => (0 : Int)/'
length_test 3 malformed-other-arm "$large" 2
change 's/ | MakotoPkg.m_sample.T_Size.v_S => (\[\] : List Int)//'
length_test 3 incomplete-record "$medium" 1
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Table controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 936c1a9d775c258d7ada3016a05f9feaa26156285508979310b90394124c8a45 ]
    grep -q '^total 2804 .* open 572$' "$tmp/out"
    echo 'Matched the ordered list of 572 open Norito statements.'
fi
