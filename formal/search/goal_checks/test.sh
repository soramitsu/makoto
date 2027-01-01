#!/bin/sh
# Exercise both report outcomes and the full edit plan without compiling
# a modified observer. Keep every changed file in a fresh directory.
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
    grep -Fq "goal_places::planted($id)" "$file"
    cat "$root/$file" "$root/$file" >twice
    check 2 patch "$id" twice
    check 2 patch "$id" empty
    test -n "$key"
done <plan.txt
check 2 patch 0 "$root/toolchain/nativeproof/np_goal.mkt"
check 2 patch 32 "$root/toolchain/nativeproof/np_goal.mkt"
printf '%s\n' '-1 -0001' '0 00000' '1 00001' >want
check 0 seeds -1 2
cmp actual want
check 0 seeds 2 1
test ! -s actual
check 2 seeds 0 9223372036854775808

stored=formal/search/samples/kamotsu-tests
mkdir -p programs "$stored/a"
printf '%s\n' 'r#"skipped"# r#"fn f() {}"#' 'r#"pub fn x() {{}}"#' >"$stored/t.txt"
echo "$stored/t.txt" >list
check 0 samples list programs
printf 'fn f() {}' >want
cmp want programs/tests-t-01.mkt
test "$(find programs -type f | wc -l)" -eq 1
check 2 samples list programs
echo "$stored/t.rs" >other
cp "$stored/t.txt" "$stored/t.rs"
check 2 samples other programs
mkdir -p formal/search/goal_checks
for name in rare scope; do
    cp "$here/${name}_goals.mkt" formal/search/goal_checks/
    echo "formal/search/goal_checks/${name}_goals.mkt" >list
    check 0 samples list programs
    cmp "$here/${name}_goals.mkt" "programs/target-$name.mkt"
done

# The compiler of a control run gives the two marker functions their bodies.
cat >marks.c <<'TEXT'
#include <stdbool.h>
#include <stdint.h>
typedef bool m_bool;
typedef uint64_t m_u64;
m_bool f_12_planted(m_u64 v_number);
m_bool f_12_planted(m_u64 v_number) {
return v_number == 0;
}
m_bool f_13_reached(m_u64 v_number) {
return v_number == 0;
}
int main(void) {
    int n = f_13_reached(3);
    n = n*2 + f_12_planted(3);
    n = n*2 + f_12_planted(4);
    n = n*2 + f_13_reached(3);
    n = n*2 + f_13_reached(3);
    return n*2 + f_13_reached(4);
}
TEXT
sed 's/_reached(m_u64 v_number)/_reached(m_u64 v_n)/' marks.c >changed.c
sh "$here/compile.sh" marks.c -o marks
code=0
./marks || code=$?
test "$code" -eq 5
code=0
GOAL_DEFECT=3 ./marks || code=$?
test "$code" -eq 21
code=0
GOAL_DEFECT=4 ./marks || code=$?
test "$code" -eq 13
code=0
sh "$here/compile.sh" changed.c -o changed 2>/dev/null || code=$?
test "$code" -ne 0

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
