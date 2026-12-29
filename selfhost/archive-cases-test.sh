#!/bin/sh
# Require every branch of each arithmetic split.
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
    "$derive" archive-coverage-v6 "$1" "$2" >"$tmp/out" || code=$?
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
cases() {
    claim "$1" "$2" "∀ (x0_kind : MakotoPkg.m_data.T_Kind) (x0_stride : Int) (x0_t : Int) (x0_n : Int),
  (h1 : x0_stride = (match x0_kind with | MakotoPkg.m_data.T_Kind.v_Small => ($3 : Int) | MakotoPkg.m_data.T_Kind.v_Medium => ($4 : Int) | MakotoPkg.m_data.T_Kind.v_Large => ($5 : Int))) →
  (h2 : x0_t = x0_stride) →
  (h3 : x0_n = $6) →
  (x0_n < (2 : Int)) ∨ ((x0_n = (3 : Int)) ∨ (x0_n = (9 : Int)))"
}
cases 0 all 1 3 9 x0_t
grep -q ' splits 1 ' "$tmp/out"
cases 3 first 2 3 9 x0_t
cases 3 middle 1 4 9 x0_t
cases 3 last 1 3 7 x0_t
cases 3 unrelated 1 3 9 x0_n
prefix='∀ (x0_step : Int) (x0_y : Int),
  (h1 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (9 : Int))) →
  (h2 : x0_y = (x0_step * (3 : Int))) →
  '
claim 0 bounded-shift "$prefix"'((0 : Int) ≤ (Makoto.pow2 x0_y)) ∧ ((Makoto.pow2 x0_y) ≤ (512 : Int))'
grep -q ' splits 1 ' "$tmp/out"
claim 3 shift-last "$prefix"'((0 : Int) ≤ (Makoto.pow2 x0_y)) ∧ ((Makoto.pow2 x0_y) ≤ (511 : Int))'
claim 3 shift-middle "$prefix"'((0 : Int) ≤ (Makoto.pow2 x0_y)) ∧ ((Makoto.pow2 x0_y) ≠ (64 : Int))'
claim 3 shift-first "$prefix"'((1 : Int) < (Makoto.pow2 x0_y)) ∧ ((Makoto.pow2 x0_y) ≤ (512 : Int))'
claim 3 missing-upper '∀ (x0_step : Int) (x0_y : Int),
  (h1 : (0 : Int) ≤ x0_y) →
  (h2 : x0_y = (x0_step * (3 : Int))) →
  ((0 : Int) ≤ (Makoto.pow2 x0_y)) ∧ ((Makoto.pow2 x0_y) ≤ (512 : Int))'
claim 3 wrong-variable '∀ (x0_step : Int) (x0_other : Int) (x0_y : Int),
  (h1 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (9 : Int))) →
  (h2 : x0_y = (x0_step * (3 : Int))) →
  ((0 : Int) ≤ (Makoto.pow2 x0_other)) ∧ ((Makoto.pow2 x0_other) ≤ (512 : Int))'
claim 3 conditional-factor '∀ (x0_step : Int) (x0_y : Int),
  (h1 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (9 : Int))) →
  (h2 : (x0_step = (1 : Int)) → (x0_y = (x0_step * (3 : Int)))) →
  ((0 : Int) ≤ (Makoto.pow2 x0_y)) ∧ ((Makoto.pow2 x0_y) ≠ (4 : Int))'
mask() {
    claim "$1" "$2" "∀ (x0_step : Int) (x0_y : Int) (x0_v : Int) (x0_mask : Int),
  (h1 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (9 : Int))) →
  (h2 : x0_y = (x0_step * (3 : Int))) →
  (h3 : (($3 : Int) ≤ x0_v) ∧ (x0_v ≤ (1 : Int))) →
  (h4 : x0_mask = (Makoto.band (8 : Nat) $4 x0_v (127 : Int))) →
  ((0 : Int) ≤ (x0_mask * (Makoto.pow2 x0_y))) ∧ ((x0_mask * (Makoto.pow2 x0_y)) ≤ (512 : Int))"
}
mask 0 masked 0 false
mask 3 unsigned-negative -1 false
mask 3 signed-negative -1 true
prefix='∀ (x0_mode : Bool) (x0_size : Int),
  (h1 : x0_size = (if x0_mode = true then (9 : Int) else (5 : Int))) →
  '
claim 0 alternative "$prefix"'(h2 : x0_mode = false) →
  x0_size ≤ (5 : Int)'
claim 3 opposite "$prefix"'(h2 : x0_mode = true) →
  x0_size ≤ (5 : Int)'
claim 3 missing-condition "$prefix"'x0_size ≤ (5 : Int)'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Arithmetic case controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 01882ea1c6aa05bce38ce1aab5062a96d6b719875ab8a3dd9762c0324aab8acc ]
    grep -q '^total 2804 .* open 665$' "$tmp/out"
    echo 'Matched the ordered list of 665 open Norito statements.'
fi
