#!/bin/sh
# Use an observed integer index to refute a universal premise.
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
    "$derive" archive-coverage-v38 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* probes 1 open 0$' "$tmp/out"
    fi
}
defs='namespace MakotoPkg

end MakotoPkg
'
inputs='∀ (x0_data : List Int) (x0_index : Int) (t0_0 : Int) (x1_value : Int) (x2_value : Int),
  (h1 : x0_index = (0 : Int)) →
  (h2 : t0_0 = (2 : Int)) →
  (h3 : x1_value = (Makoto.Seq.get x0_data x0_index)) →
  (h4 : x2_value = (Makoto.Seq.get x0_data t0_0)) →
  (h5 : x2_value ≥ (9 : Int)) →
  '
interval='∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < (3 : Int))) → ((Makoto.Seq.get x0_data b0_i) < (9 : Int))'
no="¬($interval)"
branch="(((0 : Int) ≤ t0_0) ∧ ($interval)) → (false = true)"
claim 0 negated "$inputs$no"
claim 0 implication "$inputs$branch"
claim 0 renamed "$inputs$(printf '%s' "$no" | sed 's/b0_i/b2_i/g')"
claim 3 positive "$inputs$interval"
claim 3 positive-branch "$inputs(((0 : Int) ≤ t0_0) ∨ ($interval)) → (false = true)"
claim 3 reversed "$inputs(false = true) ∨ ($interval)"
claim 3 loose "$inputs$(printf '%s' "$no" | sed 's/< (9 : Int)/< (10 : Int)/')"
claim 3 endpoint "$inputs$(printf '%s' "$no" | sed 's/< (3 : Int)/< (2 : Int)/')"
claim 3 start "$inputs$(printf '%s' "$no" | sed 's/(1 : Int) ≤/(3 : Int) ≤/')"
claim 3 different-index "$inputs$(printf '%s' "$no" | sed 's/x0_data b0_i/x0_data x0_index/')"
claim 3 other-guard "$inputs$(printf '%s' "$no" | sed 's/b0_i < (3 : Int)/t0_0 < (1 : Int)/')"
claim 3 changed-premise "$(printf '%s' "$inputs$branch" | sed 's/≥ (9 : Int)/≥ (8 : Int)/')"
claim 3 missing-premise "$(printf '%s' "$inputs$branch" | sed '/(h5 :/d')"
claim 3 bad-type "$(printf '%s' "$inputs$no" | sed 's/b0_i : Int/b0_i : Bool/')"
claim 3 unknown-index "$(printf '%s' "$inputs$no" | sed 's/(t0_0 : Int) //')"
claim 3 nested "$inputs$(printf '%s' "$no" | sed 's/→ ((Makoto/→ (∀ t0_0 : Int, (Makoto/')"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Counterexample controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 7ed06c283e73b9fc5fc39141052e705e0f80e2d18664319b91ebb2a06d907abd ]
    grep -q '^total 2804 .* open 327$' "$tmp/out"
    echo 'Matched the ordered list of 327 open Norito statements.'
fi
