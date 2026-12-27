#!/bin/sh
# Check direct integer expressions, named intermediates and a guarded remainder.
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
    "$derive" archive-coverage-v58 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* inlined 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_left (x0_value : Int) (x0_amount : Int) : Int :=
  (x0_value * (Makoto.pow2 (((16 : Int) - x0_amount) % (4294967296 : Int)))) % (65536 : Int)

def m_sample.sf_mark (x0_a : Int) (x0_b : Int) : Int :=
  Makoto.bor (8 : Nat) false (Makoto.band (8 : Nat) false x0_a (31 : Int)) x0_b

def m_sample.sf_digit (x0_value : Int) : Int :=
  if (Makoto.band (8 : Nat) false x0_value (7 : Int)) < (4 : Int) then ((65 : Int) + (Makoto.band (8 : Nat) false x0_value (7 : Int))) else ((70 : Int) + (Makoto.band (8 : Nat) false x0_value (7 : Int)))

end MakotoPkg
'
defs=$base
shift='∀ (x0_n : Int) (x0_v : Int) (x0_count : Int) (x0_result : Int),
  (h1 : x0_count = ((16 : Int) - x0_n)) →
  (h2 : ((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (4294967295 : Int))) →
  (h3 : x0_result = ((x0_v * (Makoto.pow2 x0_count)) % (65536 : Int))) →
  x0_result = (MakotoPkg.m_sample.sf_left x0_v x0_n)'
claim 0 shift "$shift"
claim 3 unknown_range "$(printf '%s' "$shift" | sed '/(h2 :/d')"
claim 3 upper_boundary "$(printf '%s' "$shift" | sed 's/4294967295/4294967296/')"
claim 3 negative "$(printf '%s' "$shift" | sed '/(h2 :/s/(0 : Int)/(-1 : Int)/')"
claim 3 wrong_exponent "$(printf '%s' "$shift" | sed 's/pow2 x0_count/pow2 x0_n/')"
claim 3 missing_argument "$(printf '%s' "$shift" | sed 's/sf_left x0_v x0_n/sf_left x0_v/')"
mask='∀ (x0_a : Int) (x0_b : Int) (x0_tmp : Int) (x0_out : Int) (x0_enabled : Bool),
  (h1 : x0_tmp = (Makoto.band (8 : Nat) false x0_b (31 : Int))) →
  (h2 : x0_out = (Makoto.bor (8 : Nat) false x0_tmp x0_a)) →
  x0_out = (MakotoPkg.m_sample.sf_mark x0_b x0_a)'
claim 0 swapped "$mask"
claim 3 alias_order "$(printf '%s' "$mask" | sed 's/sf_mark x0_b x0_a/sf_mark x0_a x0_b/')"
claim 3 missing_branch "$(printf '%s' "$mask" | sed '/(h1 :/s/h1 : /h1 : (x0_enabled = true) → /')"
claim 3 changed_bits "$(printf '%s' "$mask" | sed 's/31 : Int/15 : Int/')"
claim 3 changed_sign "$(printf '%s' "$mask" | sed '/(h2 :/s/false/true/')"
digit='∀ (x0_input : Int) (x0_n : Int) (x0_test : Bool) (x0_result : Int),
  (h1 : x0_n = (Makoto.band (8 : Nat) false x0_input (7 : Int))) →
  (h2 : x0_test = (decide (x0_n < (4 : Int)))) →
  (h3 : (x0_test = true) → (x0_result = ((65 : Int) + x0_n))) →
  (h4 : (x0_test = false) → (x0_result = ((70 : Int) + x0_n))) →
  x0_result = (MakotoPkg.m_sample.sf_digit x0_input)'
claim 0 both_paths "$digit"
claim 3 missing_false "$(printf '%s' "$digit" | sed '/(h4 :/d')"
claim 3 off_by_one "$(printf '%s' "$digit" | sed '/(h2 :/s/4 : Int/5 : Int/')"
claim 3 malformed_branch "$(printf '%s' "$digit" | sed '/(h3 :/s/65 : Int/66 : Int/')"
defs=$(printf '%s' "$base" | sed 's/x0_b : Int/x0_a : Int/')
defs="$defs
"
claim 3 duplicate_formal "$mask"
defs=$(printf '%s' "$base" | sed 's/31 : Int/30 : Int/')
defs="$defs
"
claim 3 changed_model "$mask"
defs=$(printf '%s' "$base" | sed 's/x0_amount) %/x0_n) %/')
defs="$defs
"
claim 3 captured_name "$shift"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Expression equality controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 57b713ff6de2a0283bd1c2e200207744006785d97572e54bc64e958fc8551154 ]
    grep -q '^total 2804 .* open 247$' "$tmp/out"
    echo 'Matched the ordered list of 247 open Norito statements.'
fi
