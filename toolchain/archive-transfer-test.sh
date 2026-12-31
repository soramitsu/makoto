#!/bin/sh
# Use only positive facts under known SSA aliases and check both Option arms.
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
    "$derive" archive-coverage-v15 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_ok (x2_value : Int) (x2_flag : Bool) : Prop :=
  (x2_value = (3 : Int)) ∧ (x2_flag = true)

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* transfers 1 open 0$' "$tmp/out"
    fi
}
ok=MakotoPkg.m_sample.sf_ok
different='(Makoto.toBool (x0_x > (1 : Int)))'
agrees='(Makoto.toBool (x0_x > (0 : Int)))'
eq='t2_0 = cr0'
branch="(($ok b0_n t1_0) ∧ (b0_n = x0_x))"
some="($ok b0_n $agrees)"
none="($ok x0_x $agrees)"
check_arms() {
    claim "$1" "$2" "∀ (x0_x : Int) (t1_0 : Bool) (cr0 : Option Int) (cr1 : Option Int) (t2_0 : Option Int),
  (h1 : t1_0 = (decide (x0_x > (0 : Int)))) →
  (h2 : match cr0 with | some b0_n => $4 | none => ($ok x0_x t1_0)) →
  (h3 : $3) →
  match t2_0 with | some b0_n => $5 | none => $6"
}
check_arms 0 both "$eq" "$branch" "$some" "$none"
check_arms 3 discriminant 't2_0 = cr1' "$branch" "$some" "$none"
check_arms 3 implication 'False → (t2_0 = cr0)' "$branch" "$some" "$none"
check_arms 3 disjunction '(t2_0 = cr0) ∨ (t2_0 = cr1)' "$branch" "$some" "$none"
check_arms 3 some "$eq" "$branch" "($ok b0_n $different)" "$none"
check_arms 3 none "$eq" "$branch" "$some" "($ok x0_x $different)"
check_arms 3 binder "$eq" "$branch" "($ok (0 : Int) $agrees)" "$none"
check_arms 3 not-both "$eq" "(($ok b0_n t1_0) ∨ (b0_n = x0_x))" "$some" "$none"
check_arms 3 negative "$eq" "(¬($ok b0_n t1_0))" "$some" "$none"
check_arms 3 guard "$eq" "(False → ($ok b0_n t1_0))" "$some" "$none"
check_arms 3 nested "$eq" "(∀ b0_n : Int, (False → ($ok b0_n t1_0)))" "$some" "$none"
check_arms 3 trailing-arm "$eq" "$branch" "$some" "$none | none => False"
direct() {
    claim "$1" "$2" "∀ (x0_x : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Bool),
  (h1 : t0_0 = x0_x) →
  (h2 : $3) →
  (h3 : $4) →
  $ok x0_x t2_0"
}
fact="($ok t1_0 t2_0)"
link='t1_0 = t0_0'
direct 0 alias "$link" "$fact"
direct 3 false-link 'False → (t1_0 = t0_0)' "$fact"
direct 3 skip 't1_0 = t1_0' "$fact"
direct 3 nested-scope "$link" "(∀ t1_0 : Int, (False → $fact))"
direct 3 wrong-polarity "$link" "(¬$fact)"
direct 3 missing-branch "$link" "($fact ∨ (t0_0 = x0_x))"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Contract transfer controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = c9d1186c8278147205521011bf8bebb1b9af502d4f4cbd440369040469e96c25 ]
    grep -q '^total 2804 .* open 524$' "$tmp/out"
    echo 'Matched the ordered list of 524 open Norito statements.'
fi
