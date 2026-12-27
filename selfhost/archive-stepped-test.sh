#!/bin/sh
# Compare the recursive list step with the actual sequence of stores.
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
    "$derive" archive-coverage-v47 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* steps 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_fill (x0_data : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_data) = (8 : Int)) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (8 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_data else (Makoto.Seq.update (MakotoPkg.m_test.sf_fill x0_data (x0_n - (1 : Int))) (x0_n - (1 : Int)) (7 : Int))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_test.sf_pair (x0_data : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_data) = (8 : Int)) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (8 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_data else (let b3_prev : List Int := MakotoPkg.m_test.sf_pair x0_data (x0_n - (1 : Int)); let b4_i : Int := x0_n - (1 : Int); let b5_next : List Int := Makoto.Seq.update b3_prev b4_i (7 : Int); Makoto.Seq.update b5_next ((8 : Int) - x0_n) (b4_i + (1 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
facts='∀ (x0_data : List Int) (x1_buf : List Int) (x2_buf : List Int) (x3_buf : List Int) (x1_i : Int) (x2_i : Int) (t0_0 : Int) (t1_0 : Int),
  (h1 : (Makoto.Seq.len x0_data) = (8 : Int)) →
  (h2 : ((0 : Int) ≤ x1_i) ∧ (x1_i < (8 : Int))) →
  (h3 : x2_i = (x1_i + (1 : Int))) →
  (h4 : t0_0 = x1_i) →
  (h5 : x2_buf = (Makoto.Seq.update x1_buf t0_0 (7 : Int))) →
  '
single="$facts(h6 : x1_buf = (MakotoPkg.m_test.sf_fill x0_data x1_i)) →
  x2_buf = (MakotoPkg.m_test.sf_fill x0_data x2_i)"
pair="$facts(h6 : x1_buf = (MakotoPkg.m_test.sf_pair x0_data x1_i)) →
  (h7 : t1_0 = ((7 : Int) - x1_i)) →
  (h8 : x3_buf = (Makoto.Seq.update x2_buf t1_0 (x1_i + (1 : Int)))) →
  x3_buf = (MakotoPkg.m_test.sf_pair x0_data x2_i)"
claim 0 single "$single"
claim 0 nested "$pair"
claim 3 no-prior "$(printf '%s' "$single" | sed '/(h6 :/d')"
claim 3 guarded-prior "$(printf '%s' "$single" | sed 's/h6 : /h6 : (false = true) → /')"
claim 3 missing-guard "$(printf '%s' "$single" | sed '/(h1 :/d')"
claim 3 outside "$(printf '%s' "$single" | sed 's/x1_i < (8/x1_i ≤ (8/')"
claim 3 base-case "$(printf '%s' "$single" | sed '/(h2 :/d')"
claim 3 wrong-delta "$(printf '%s' "$single" | sed 's/+ (1 : Int)/+ (2 : Int)/')"
claim 3 wrong-value "$(printf '%s' "$pair" | sed '/(h5 :/s/(7 : Int)/(6 : Int)/')"
claim 3 wrong-index "$(printf '%s' "$pair" | sed '/(h7 :/s/(7 : Int)/(6 : Int)/')"
claim 3 wrong-order "$(printf '%s' "$pair" | sed 's/update x2_buf/update x1_buf/')"
claim 3 wrong-equation "$(printf '%s' "$pair" | sed '/(h6 :/s/sf_pair/sf_fill/')"
defs=$(printf '%s' "$base" | sed 's/sf_pair x0_data (x0_n - (1/sf_pair x0_data (x0_n - (2/')
defs="$defs
"
claim 3 wrong-recursion "$pair"
defs=$(printf '%s' "$base" | sed 's/let b4_i : Int := x0_n/let b4_i : Int := x2_i/')
defs="$defs
"
claim 3 caller-capture "$pair"
defs=$(printf '%s' "$base" | sed 's/termination_by (x0_n/termination_by (x1_i/')
defs="$defs
"
claim 3 wrong-measure "$pair"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Recursive update controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = e37aeb1619a816dda0dbd0bcbd1b4473921dc4f09d280259888f38446f098af2 ]
    grep -q '^total 2804 .* open 285$' "$tmp/out"
    echo 'Matched the ordered list of 285 open Norito statements.'
fi
