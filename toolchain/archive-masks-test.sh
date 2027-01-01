#!/bin/sh
# Closed unsigned 64-bit masks in contextually resolved scalar guards.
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
    "$derive" archive-coverage-v13 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_classify (x2_size : Int) : Int :=
  if (x2_size = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x2_size ((x2_size - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (3 : Int) else (if (x2_size ≤ (16 : Int)) ∧ ((8 : Int) ≤ x2_size) then (7 : Int) else (9 : Int))

def m_sample.sf_low (x2_size : Int) : Int :=
  if ((Makoto.band (64 : Nat) false x2_size (127 : Int)) = (127 : Int)) ∧ ((0 : Int) ≤ x2_size) then (5 : Int) else (6 : Int)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* masks 1 open 0$' "$tmp/out"
    fi
}
base=$defs
test_value() {
    claim "$1" "$2" "∀ (x0_raw : Int) (t0_copy : Int),
  (h1 : x0_raw = ($4 : Int)) →
  (h2 : t0_copy = x0_raw) →
  (MakotoPkg.m_sample.sf_$3 t0_copy) = ($5 : Int)"
}
test_value 0 zero classify 0 3
test_value 0 unit classify 1 9
test_value 0 lower classify 8 7
test_value 0 upper classify 16 7
test_value 0 outside classify 32 9
test_value 0 composite classify 12 3
test_value 0 high-bit classify 9223372036854775808 9
test_value 0 full-width classify 18446744073709551615 3
test_value 3 high-bit-wrong classify 9223372036854775808 3
test_value 3 off-by-one classify 15 7
test_value 3 outside-wrong classify 32 7
test_value 3 wrong-compound classify 12 9
test_value 3 negative classify -1 3
test_value 3 above-width classify 18446744073709551616 3
test_value 0 all-low low 18446744073709551615 5
test_value 0 missing-one low 254 6
test_value 3 missing-wrong low 254 5
test_value 3 missing-symbol unknown 127 5
change() {
    defs=$(printf '%s' "$base" | sed "$1")
    defs="$defs
"
    [ "$base" != "$defs" ]
}
change 's/(64 : Nat) false/(64 : Nat) true/g'
test_value 3 signed low 127 5
change 's/(64 : Nat)/(32 : Nat)/g'
test_value 3 narrower classify 16 7
change 's/18446744073709551616/0/'
test_value 3 zero-modulus classify 16 7
change 's/ - (1 : Int)/ - (2 : Int)/'
test_value 3 negative-dividend classify 1 9
change 's/Makoto.band/Makoto.bor/g'
test_value 3 other-operation classify 16 7
change 's/≤ (16 : Int)/< (16 : Int)/'
test_value 3 strict-bound classify 16 7
test_value 0 changed-bound classify 16 9
change 's/if ((Makoto.band/if h0 : ((Makoto.band/'
test_value 3 named-guard low 127 5
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Mask controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 9bf2711809288282600bca06b5260edf33e69de01766ea7290e4fce7a918d0df ]
    grep -q '^total 2804 .* open 554$' "$tmp/out"
    echo 'Matched the ordered list of 554 open Norito statements.'
fi
