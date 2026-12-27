#!/bin/sh
# Reduce an exhaustive match with a typed literal None scrutinee and preserve its context.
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
    "$derive" archive-coverage-v16 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

structure m_sample.T_Item where
  f_tag : Int
deriving DecidableEq

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* empty 1 open 0$' "$tmp/out"
    fi
}
record=MakotoPkg.m_sample.T_Item
yes='((1 : Int) = (1 : Int))'
no='((2 : Int) = (1 : Int))'
pos="match (none : Option Int) with | some b0_x => $no | none => $yes"
neg="match (none : Option Int) with | some b0_x => $yes | none => $no"
claim 0 selected "$pos"
claim 0 both "($pos) ∧ (¬($neg))"
claim 0 record "match (none : Option $record) with | some b0_item => (b0_item.f_tag = (1 : Int)) | none => True"
claim 3 opposite "$neg"
claim 3 negation "¬($pos)"
claim 3 conjunct "($pos) ∧ ($neg)"
claim 3 wrong-tag "match (some (2 : Int)) with | some b0_x => $no | none => $yes"
claim 3 swapped "match (none : Option Int) with | none => $yes | some b0_x => $no"
claim 3 missing "match (none : Option Int) with | some b0_x => $yes"
claim 3 duplicate "$pos | none => False"
claim 3 duplicate-in-arm "match (none : Option Int) with | some b0_x => ($no | none => True) | none => $yes"
claim 3 untyped "match none with | some b0_x => $no | none => $yes"
claim 3 bad-binder "match (none : Option Int) with | some => $no | none => $yes"
claim 3 undeclared "match (none : Option MakotoPkg.m_sample.T_Other) with | some b0_item => $no | none => $yes"
defs="$defs$defs"
claim 3 duplicate-declaration "match (none : Option $record) with | some b0_item => $no | none => $yes"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Empty option controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 3535cb2e95d0b64ebba028025953c721d36c858b5f51afc7ee9cf13e1f8bc53b ]
    grep -q '^total 2804 .* open 511$' "$tmp/out"
    echo 'Matched the ordered list of 511 open Norito statements.'
fi
