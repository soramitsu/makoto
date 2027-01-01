#!/bin/sh
# Closed comparisons, byte slices and canonical continuation encodings.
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
    "$derive" archive-coverage-v10 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Tiny | v_Regular | v_Other
deriving DecidableEq

inductive m_sample.T_Alternative where
  | v_Tiny | v_Regular
deriving DecidableEq

def m_sample.sf_adjust (x1_arg : Int) (x1_mod : Int) : Int :=
  if x1_arg < (128 : Int) then x1_arg else (x1_arg - x1_mod)

def m_sample.sf_gate (x1_arg : Int) (x1_flag : Bool) : Prop :=
  x1_arg = (if x1_flag = true then (1 : Int) else (2 : Int))

def m_sample.sf_count (x5_value : Int) : Int :=
  if g0 : x5_value ≥ (0 : Int) then (if c1 : x5_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_sample.sf_count (x5_value / (128 : Int))))) else (0 : Int)
termination_by (x5_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_low (x5_data : List Int) (x5_at : Int) (x5_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x5_data)) → (((0 : Int) ≤ (Makoto.Seq.get x5_data w0)) ∧ ((Makoto.Seq.get x5_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x5_at) ∧ ((0 : Int) ≤ x5_n)) ∧ ((x5_at + x5_n) ≤ (Makoto.Seq.len x5_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x5_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x5_data x5_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_sample.sf_low x5_data (x5_at + (1 : Int)) (x5_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x5_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_encoding (x5_data : List Int) (x5_at : Int) (x5_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x5_data)) → (((0 : Int) ≤ (Makoto.Seq.get x5_data w0)) ∧ ((Makoto.Seq.get x5_data w0) ≤ (255 : Int))))) ∧ (x5_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x5_at; let b2_chain : Int := Makoto.Seq.len x5_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x5_value < (128 : Int) then ((Makoto.Seq.get x5_data x5_at) = x5_value) else (if c4 : (Makoto.Seq.get x5_data x5_at) = ((128 : Int) + (x5_value % (128 : Int))) then (MakotoPkg.m_sample.sf_encoding x5_data (x5_at + (1 : Int)) (x5_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x5_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#d.example.2\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.example.2' "$tmp/out"
    else
        grep -q '^total 1 .* ground 1 open 0$' "$tmp/out"
    fi
}
base=$defs
count=MakotoPkg.m_sample.sf_count
low=MakotoPkg.m_sample.sf_low
encoding=MakotoPkg.m_sample.sf_encoding
adjust=MakotoPkg.m_sample.sf_adjust
gate=MakotoPkg.m_sample.sf_gate
mode=MakotoPkg.m_sample.T_Mode
a=$mode.v_Tiny
b=$mode.v_Regular
choice() {
    claim "$1" "$2" "(if $3 = $4 then (1 : Int) else (2 : Int)) = ($5 : Int)"
}
choice 0 same "$a" "$a" 1
choice 0 distinct "$a" "$b" 2
choice 3 wrong-arm "$a" "$b" 1
choice 3 unknown "$a" "$mode.v_Unknown" 2
choice 3 other-sort "$a" MakotoPkg.m_sample.T_Alternative.v_Tiny 2
claim 0 gate "($gate (1 : Int) (Makoto.toBool ($a ≠ $b)))"
claim 3 gate-wrong "($gate (1 : Int) (Makoto.toBool ($a = $b)))"
claim 0 signed "(($adjust (255 : Int) (256 : Int)) = (-1 : Int)) ∧ ($a ≠ $b)"
claim 3 signed-off-by-one "(($adjust (255 : Int) (256 : Int)) = (0 : Int)) ∧ ($a ≠ $b)"
claim 3 unknown-guard "(if $a = $mode.v_Unknown then (1 : Int) else (2 : Int)) = (2 : Int)"
claim 0 groups-zero "($count (0 : Int)) = (1 : Int)"
claim 0 groups-before "($count (127 : Int)) = (1 : Int)"
claim 0 groups-after "($count (128 : Int)) = (2 : Int)"
claim 3 groups-wrong "($count (128 : Int)) = (1 : Int)"
claim 0 groups-max "($count (18446744073709551615 : Int)) = (10 : Int)"
claim 3 groups-negative "($count (-1 : Int)) = (1 : Int)"
claim 3 overflow "($count ((18446744073709551615 : Int) + (2 : Int))) = (1 : Int)"
claim 3 zero-divisor "($count ((2 : Int) / (0 : Int))) = (1 : Int)"
claim 3 product-overflow "($count ((9223372036854775808 : Int) * (2 : Int))) = (1 : Int)"
data='([(13 : Int), (128 : Int), (1 : Int), (7 : Int)] : List Int)'
sub="(Makoto.Seq.subrange $data (1 : Int) (3 : Int))"
claim 0 part "$sub = ([(128 : Int), (1 : Int)] : List Int)"
claim 0 length "(Makoto.Seq.len $sub) = (2 : Int)"
claim 3 order "$sub = ([(1 : Int), (128 : Int)] : List Int)"
claim 3 length-wrong "$sub = ([(128 : Int)] : List Int)"
claim 3 negative-index "(Makoto.Seq.subrange $data (-1 : Int) (1 : Int)) = ([(13 : Int)] : List Int)"
claim 3 past-end "(Makoto.Seq.subrange $data (3 : Int) (5 : Int)) = ([(7 : Int)] : List Int)"
claim 3 reversed "(Makoto.Seq.subrange $data (3 : Int) (1 : Int)) = ([] : List Int)"
claim 0 matching-parts "$sub = (Makoto.Seq.subrange $data ((2 : Int) - (1 : Int)) (3 : Int))"
claim 0 low-bits "($low $data (1 : Int) (2 : Int)) = (128 : Int)"
claim 3 low-wrong "($low $data (1 : Int) (2 : Int)) = (256 : Int)"
claim 3 low-bad-index "($low $data (3 : Int) (2 : Int)) = (7 : Int)"
claim 0 encoded "($encoding $data (1 : Int) (128 : Int))"
claim 3 encoded-wrong "($encoding $data (1 : Int) (129 : Int))"
claim 3 encoded-wrong-offset "($encoding $data (0 : Int) (128 : Int))"
claim 3 truncated "($encoding ([(128 : Int)] : List Int) (0 : Int) (128 : Int))"
claim 3 nonminimal "($encoding ([(128 : Int), (0 : Int)] : List Int) (0 : Int) (0 : Int))"
claim 3 byte-domain "($encoding ([(128 : Int), (1 : Int), (300 : Int)] : List Int) (0 : Int) (128 : Int))"
claim 0 replicated "($encoding (List.replicate (2 : Nat) (23 : Int)) (1 : Int) (23 : Int))"
claim 3 bad-replicate "($encoding (List.replicate (2 : Nat) (23 : Int)) (2 : Int) (23 : Int))"
# Re-pin every altered equation, so a digest mismatch cannot mask a bad rule.
change() {
    defs=$(printf '%s' "$base" | sed "$1")
    defs="$defs
"
    [ "$base" != "$defs" ]
}
change 's/x5_value < (128 : Int)/x5_value < (129 : Int)/'
claim 3 count-guard "($count (128 : Int)) = (2 : Int)"
change 's/x5_value \/ (128 : Int)/x5_value \/ (129 : Int)/'
claim 3 count-step "($count (128 : Int)) = (2 : Int)"
change 's/ % (128 : Int)/ % (127 : Int)/'
claim 3 digit-base "($low $data (1 : Int) (2 : Int)) = (128 : Int)"
change 's/((128 : Int) + (x5_value %/((129 : Int) + (x5_value %/'
claim 3 continuation "($encoding $data (1 : Int) (128 : Int))"
change 's/if x1_flag = true/if h : x1_flag = true/'
claim 3 named-guard "($gate (1 : Int) true)"
change 's/| v_Regular |/| v_Unknown |/'
choice 3 missing "$a" "$b" 2
change 's/| v_Regular |/| v_Regular | v_Regular |/'
choice 3 duplicate "$a" "$b" 2
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Ground controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fdf2c1ad1b1798a0e33aab668edf0aa5340037b793065bcfa85006c619323c9a ]
    grep -q '^total 2804 .* open 582$' "$tmp/out"
    echo 'Matched the ordered list of 582 open Norito statements.'
fi
