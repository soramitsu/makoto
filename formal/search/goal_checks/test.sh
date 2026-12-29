#!/bin/sh
# Exercise both report outcomes and the full edit plan without compiling
# a modified Rust observer. Keep every changed file in a fresh directory.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=$(sh "$here/build.sh" "$tmp")
bin=$(realpath "$bin")
cd "$tmp"

check() {
    expected=$1
    shift
    code=0
    "$bin" "$@" >actual 2>error || code=$?
    test "$expected" = "$code"
    if test "$code" = 2; then test ! -s actual; fi
}

"$bin" plan >plan.txt
test "$(wc -l <plan.txt)" -eq 31
: >empty
while read -r id key file; do
    if [ ! -f "$file" ]; then
        mkdir -p "$(dirname "$file")"
        cp "$root/$file" "$file"
    fi
    "$bin" patch "$id" "$file" >changed
    mv changed "$file"
    case "$file" in
        crates/ukehi/*) owner=crate ;;
        *) owner=ukehi ;;
    esac
    grep -Fq "$owner::planted($id)" "$file"
    cat "$root/$file" "$root/$file" >twice
    check 2 patch "$id" twice
    check 2 patch "$id" empty
    test -n "$key"
done <plan.txt
proof=crates/kamotsu/src/native_proof
check 0 patch 0 "$root/$proof/derivation.rs"
grep -Fq 'pub(super) fn normalize(' actual
grep -Fq 'pub(super) fn expand(' actual
printf '%s\n' '-1 -0001' '0 00000' '1 00001' >want
check 0 seeds -1 2
cmp actual want
check 0 seeds 2 1
test ! -s actual
check 2 seeds 0 9223372036854775808

mkdir -p programs crates/kamotsu/tests
printf '%s\n' 'r#"skipped"# r#"fn f() {}"#' 'r#"pub fn x() {{}}"#' >crates/kamotsu/tests/t.rs
echo crates/kamotsu/tests/t.rs >list
check 0 samples list programs
printf 'fn f() {}' >want
cmp want programs/tests-t-01.mkt
test "$(find programs -type f | wc -l)" -eq 1
check 2 samples list programs
printf '%s\n' '{"executable":null}' '{"target":{"name":"goal_claims"},"executable":"/my build/observer"}' >cargo.log
check 0 harness cargo.log
printf '/my build/observer' >want
cmp want actual
cat cargo.log cargo.log >twice
check 2 harness twice

# One source and two shares of one package. Keep the within-package
# goal order even when the file name sorts before the source.
echo '{}' >meta
printf '%s\n' tests-t-01.mkt a.v2.json >files
printf '%s\n' 0 0 >codes
cat >rows <<'JSON'
{"file":"tests-t-01.mkt","goals":1,"changed":1,"satisfied":0,"false":0,"attempts":0,"accepted":{"open":1},"false_by_rule":{},"attack":{},"reached":{},"where":{},"found":[]}
{"file":"a.v2.json","goals":2,"changed":3,"satisfied":2,"false":1,"attempts":3,"submitted":1,"accepted":{"direct":2},"false_by_rule":{"direct":1},"attack":{},"reached":{"2":1},"where":{"2":[[2,7]]},"found":[]}
{"file":"a.v2.json","goals":1,"changed":1,"satisfied":1,"false":0,"attempts":1,"accepted":{"direct":1},"false_by_rule":{},"attack":{},"reached":{"2":0},"where":{"2":[[2,19]]},"found":[]}
JSON
check 0 plain meta rows files codes 2 plain
grep -Fxq '4 goals of 2 programs, 3 accepted; 5 versions tried, 3 with satisfied hypotheses, 1 false; 4 translations and 1 certificates tried; 0 findings' actual
grep -Fq '"strict-quotient":1' plain
check 0 select rows 2
printf '{"a.v2.json": [[2, 7], [2, 19]]}' >only
cmp only actual
sed '1s/tests-t-01.mkt/a.v2.json/' rows >duplicate
check 1 plain meta duplicate files codes 2 bad
grep -Fq 'INCOMPLETE: 3 of 3 lines' error
test ! -e bad
printf '%s\n' 0 7 >failed
check 1 plain meta rows files failed 2 bad
grep -Fq 'exits [0, 7]' error
test ! -e bad
printf '%s\n' '{"file":"a.v2.json","reached":{"2":3},"found":[{"why":"panic"}]}' >control
check 0 control 2 only control codes 2 miss
grep -Fxq 'strict-quotient: NOT found, 3 false goals there from 2 goals' actual
check 1 report plain miss 1 60 missed
grep -Fq '"found": false' missed
printf '%s\n' '{"file":"a.v2.json","reached":{"2":1},"found":[{"goal":"g","change":0,"why":"accepted"}]}' >>control
check 0 control 2 only control codes 2 hit
grep -Fxq 'strict-quotient: found, 4 false goals there: a.v2.json g, accepted' actual
check 0 report plain hit 1 60 passed
grep -Fq '"found": true' passed
check 2 report plain hit 2 60 bad
check 1 control 2 only control failed 2 bad
test ! -e bad
echo "Checked 31 proof rule edits, source selection, worker counts and control results."
