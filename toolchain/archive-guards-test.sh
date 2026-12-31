#!/bin/sh
# Changing the polarity of a Boolean equality must exchange both complete branches.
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
    "$derive" archive-coverage-v21 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_term (x0_z : Int) : Int := (x0_z + (1 : Int))

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* guards 1 open 0$' "$tmp/out"
    fi
}
flag='(decide (x0_x ≠ x0_y))'
test='(if t0_0 = true then (7 : Int) else (9 : Int))'
reversed='(if x0_x = x0_y then (9 : Int) else (7 : Int))'
wrong='(if x0_x = x0_y then (7 : Int) else (9 : Int))'
changed='(if x0_x = (3 : Int) then (9 : Int) else (7 : Int))'
check_arms() {
    claim "$1" "$2" "∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (cr0 : Option Int) (cr1 : Option Int) (t1_0 : Option Int),
  (h1 : t0_0 = $3) →
  (h2 : match cr0 with | some b0_n => (b0_n = (MakotoPkg.m_sample.sf_term $4)) | none => ($4 = (7 : Int))) →
  (h3 : t1_0 = $5) →
  match t1_0 with | some b0_n => (b0_n = (MakotoPkg.m_sample.sf_term $6)) | none => ($7 = (7 : Int))"
}
check_arms 0 reverse "$flag" "$test" cr0 "$reversed" "$reversed"
check_arms 0 direct '(decide (x0_x = x0_y))' "$test" cr0 "$wrong" "$wrong"
check_arms 3 unswapped "$flag" "$test" cr0 "$wrong" "$wrong"
check_arms 3 none "$flag" "$test" cr0 "$reversed" "$wrong"
check_arms 3 some "$flag" "$test" cr0 "$wrong" "$reversed"
check_arms 3 changed-operand "$flag" "$test" cr0 "$changed" "$changed"
check_arms 3 wrong-scrutinee "$flag" "$test" cr1 "$reversed" "$reversed"
check_arms 3 changed-flag '(decide (x0_x = x0_y))' "$test" cr0 "$reversed" "$reversed"
check_arms 3 wrong-constant "$flag" '(if t0_0 = true then (8 : Int) else (9 : Int))' cr0 "$reversed" "$reversed"
check_arms 3 unsupported "$flag" '(if c0 : t0_0 = true then (8 : Int) else (9 : Int))' cr0 "$reversed" "$reversed"
check_arms 3 non-true "$flag" '(if t0_0 = false then (7 : Int) else (9 : Int))' cr0 "$reversed" "$reversed"
check_arms 3 capture "$flag" '(if b0_n = x0_y then (9 : Int) else (7 : Int))' cr0 "$reversed" "$reversed"
check_arms 0 chosen "$flag" '(if true = true then (7 : Int) else (9 : Int))' cr0 '(7 : Int)' '(7 : Int)'
check_arms 3 other "$flag" '(if true = false then (7 : Int) else (9 : Int))' cr0 '(7 : Int)' '(7 : Int)'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Guarded contract controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 25f2650aeb0f86dc8354e8dee950843de3684207cd6f1939c97dec25e5ee74e0 ]
    grep -q '^total 2804 .* open 469$' "$tmp/out"
    echo 'Matched the ordered list of 469 open Norito statements.'
fi
