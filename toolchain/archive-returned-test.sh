#!/bin/sh
# Use a selected return equation only with the same option and both conditional arms.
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
    "$derive" archive-coverage-v49 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* returns 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_space (x0_size : Int) : Int :=
  x0_size + (3 : Int)

end MakotoPkg
'
defs=$base
selected='∀ (x0_flag : Bool) (x0_at : Int) (x0_size : Int) (x0_next : Int) (x0_other : Int) (t1_0 : Int) (t2_0 : Int) (cr4 : Int) (cr8 : Option Int) (t9_0 : Option Int) (x0_receipt : Option Int) (x0_unused : Option Int),
  (h1 : t1_0 = x0_size) →
  (h2 : t2_0 = x0_size) →
  (h3 : cr4 = (if x0_flag = true then (MakotoPkg.m_test.sf_space t1_0) else (8 : Int))) →
  (h4 : match cr8 with | some b0_n => (((0 : Int) ≤ b0_n) ∧ (b0_n = (x0_at + (if x0_flag = true then (MakotoPkg.m_test.sf_space t2_0) else (8 : Int))))) | none => True) →
  (h5 : t9_0 = cr8) →
  (h6 : x0_receipt = t9_0) →
  (h7 : x0_receipt = (some x0_next)) →
  x0_next = (x0_at + cr4)'
claim 0 selected "$selected"
claim 3 different-option "$(printf '%s' "$selected" | sed 's/t9_0 = cr8/t9_0 = x0_unused/')"
claim 3 no-value "$(printf '%s' "$selected" | sed '/(h7 :/d')"
claim 3 different-value "$(printf '%s' "$selected" | sed 's/some x0_next/some x0_other/')"
claim 3 no-connection "$(printf '%s' "$selected" | sed '/(h5 :/d')"
claim 3 conditional "$(printf '%s' "$selected" | sed 's/h4 : /h4 : (false = true) → /')"
claim 3 disjunction "$(printf '%s' "$selected" | sed 's/∧/∨/')"
claim 3 negative-branch "$(printf '%s' "$selected" | sed 's/∧/→/')"
claim 3 altered-alias "$(printf '%s' "$selected" | sed 's/t2_0 = x0_size/t2_0 = x0_other/')"
claim 3 altered-condition "$(printf '%s' "$selected" | sed '/(h4 :/s/x0_flag = true/x0_flag = false/')"
claim 3 altered-branch "$(printf '%s' "$selected" | sed '/(h4 :/s/(8 : Int)/(9 : Int)/')"
claim 3 different-offset "$(printf '%s' "$selected" | sed '/(h4 :/s/x0_at +/x0_other +/')"
claim 3 different-binder "$(printf '%s' "$selected" | sed 's/b0_n =/x0_other =/')"
claim 3 shadowed-alias "$(printf '%s' "$selected" | sed 's/h2 : /h2 : (false = true) → /')"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Return equation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fabb28d109c3e220b85520134fdb346d0995c4fba82995d02b3d2ccb64edb758 ]
    grep -q '^total 2804 .* open 277$' "$tmp/out"
    echo 'Matched the ordered list of 277 open Norito statements.'
fi
