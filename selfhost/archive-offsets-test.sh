#!/bin/sh
# Check power-of-two alignment guards and the exact conditional size model.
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
    "$derive" archive-coverage-v70 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* offsets 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Kind where
  | v_Packed | v_Other
deriving DecidableEq
instance : Inhabited MakotoPkg.m_sample.T_Kind := ⟨MakotoPkg.m_sample.T_Kind.v_Packed⟩

def m_test.sf_start (x0_kind : MakotoPkg.m_sample.T_Kind) (x0_a : Int) : Int :=
  if (x0_a = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_a ((x0_a - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_kind = MakotoPkg.m_sample.T_Kind.v_Packed) ∨ (x0_a ≤ (8 : Int)) then (40 : Int) else (if x0_a = (16 : Int) then (48 : Int) else (if x0_a = (32 : Int) then (64 : Int) else x0_a)))

end MakotoPkg
'
defs=$base
kind='MakotoPkg.m_sample.T_Kind'
model='(MakotoPkg.m_test.sf_start x0_layout x0_n)'
vars="∀ (x0_layout : $kind) (x0_n : Int) (x0_zero : Bool) (x0_p : Int) (x0_mask : Int) (x0_bad : Bool) (x0_entry : $kind) (x0_kind : Bool) (x0_small : Bool) (x0_ret : Int) (x0_other : Int),"
prefix="$vars
  (h1 : x0_zero = (decide (x0_n = (0 : Int)))) →
  (h2 : (x0_zero = false) → (x0_p = (x0_n - (1 : Int)))) →
  (h3 : (x0_zero = false) → (x0_mask = (Makoto.band (64 : Nat) false x0_n x0_p))) →
  (h4 : (x0_zero = false) → (x0_bad = (decide (x0_mask ≠ (0 : Int))))) →"
invalid="$prefix
  (h5 : (x0_zero = true) ∨ (x0_bad = true)) →
  (0 : Int) = $model"
claim 0 invalid "$invalid"
claim 3 opposite_test "$(printf '%s' "$invalid" | sed '/(h4 :/s/≠/=/')"
claim 3 wrong_width "$(printf '%s' "$invalid" | sed '/(h3 :/s/64/32/')"
claim 3 different_predecessor "$(printf '%s' "$invalid" | sed '/(h2 :/s/1 : Int/2 : Int/')"
claim 3 wrong_guard "$(printf '%s' "$invalid" | sed '/(h2 :/s/false/true/')"
claim 3 different_operand "$(printf '%s' "$invalid" | sed '/(h3 :/s/x0_n/x0_other/')"
valid="$prefix
  (h5 : (x0_zero = false) ∧ (x0_bad = false)) →
  (h6 : x0_entry = $kind.v_Packed) →
  (h7 : x0_kind = (decide (x0_layout = x0_entry))) →
  (h8 : (x0_kind = false) → (x0_small = (decide (x0_n ≤ (8 : Int))))) →"
flat="$valid
  (h9 : (x0_kind = true) ∨ (x0_small = true)) →
  (40 : Int) = $model"
claim 0 flat "$flat"
claim 3 variant "$(printf '%s' "$flat" | sed '/(h6 :/s/v_Packed/v_Other/')"
claim 3 threshold "$(printf '%s' "$flat" | sed '/(h8 :/s/8 : Int/16 : Int/')"
claim 3 missing_test "$(printf '%s' "$flat" | sed '/(h4 :/d')"
claim 3 wrong_zero "$(printf '%s' "$flat" | sed '/(h1 :/s/0 : Int/1 : Int/')"
large="$valid
  (h9 : (x0_kind = false) ∧ (x0_small = false)) →
  (h10 : (x0_n = (16 : Int)) → (x0_ret = (48 : Int))) →
  (h11 : (x0_n = (32 : Int)) → (x0_ret = (64 : Int))) →
  (h12 : ((x0_n ≠ (16 : Int)) ∧ (x0_n ≠ (32 : Int))) → (x0_ret = x0_n)) →"
rounded="$large
  x0_ret = $model"
claim 0 rounded "$rounded"
claim 3 wrong_middle "$(printf '%s' "$rounded" | sed '/(h11 :/s/64 : Int/63 : Int/')"
claim 3 missing_final "$(printf '%s' "$rounded" | sed '/(h12 :/d')"
claim 3 different_model_argument "$(printf '%s' "$rounded" | sed '/^  x0_ret =/s/x0_n/x0_other/')"
bounded="$large
  (x0_ret = (0 : Int)) ∨ (x0_ret ≥ (40 : Int))"
claim 0 bounded "$bounded"
claim 3 shifted_mask "$(printf '%s' "$bounded" | sed '/(h3 :/s/band/bor/')"
claim 3 missing_exception "$(printf '%s' "$bounded" | sed '/(h10 :/d')"
claim 3 bad_boundary "$(printf '%s' "$bounded" | sed '/(h8 :/s/≤/</')"
claim 3 no_mask "$(printf '%s' "$bounded" | sed '/(h3 :/d')"
claim 3 short_output "$(printf '%s' "$bounded" | sed '/(h10 :/s/48 : Int/39 : Int/')"
defs=$(printf '%s' "$base" | sed 's/18446744073709551616/3/')
defs="$defs
"
claim 3 modulus "$invalid"
defs=$(printf '%s' "$base" | sed 's/then (64 : Int)/then (65 : Int)/')
defs="$defs
"
claim 3 changed_result "$rounded"
defs=$(printf '%s' "$base" | sed 's/≤ (8 : Int)/≤ (16 : Int)/')
defs="$defs
"
claim 3 changed_threshold "$rounded"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Alignment controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b0cd418eedb4302778e878680b14ea318351588c3995403fcc91363804c076c4 ]
    grep -q '^total 2804 .* offsets 4 open 200$' "$tmp/out"
    echo 'Matched the ordered list of 200 open Norito statements.'
fi
