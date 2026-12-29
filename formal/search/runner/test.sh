#!/usr/bin/env bash
# Exercise the search protocol on known process transcripts. The fixture
# never runs a modified compiler and has no access to a proof cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
runner=${1:-}
if [[ -z $runner ]]; then runner=$(sh "$here/build.sh" "$tmp"); fi
export MAKOTO_SEARCH_RUNNER=$runner
MAKOTO_PROGRAMS=$(sh "$here/../programs/build.sh" "$tmp")
export MAKOTO_PROGRAMS

check() {
    local code=0 want=$1
    shift
    "$runner" "$@" >"$tmp/out" 2>"$tmp/error" || code=$?
    test "$code" = "$want"
    if ((code == 2)); then test ! -s "$tmp/out"; fi
}
printf '%s\n' 'Interpreter  running' 'error[R2]: first' 'error[R1]: second' >"$tmp/err"
check 3 status 1 "$tmp/err"
grep -Fxq '{"kind":"fault R1,R2","message":"first"}' "$tmp/out"
printf '%s\n' 'error[K0201]: open goal' >"$tmp/err"
check 4 status 1 "$tmp/err"
grep -Fxq '{"kind":"refused K0201","message":"open goal"}' "$tmp/out"
printf 'first\nwrong\nlast\n' >"$tmp/observed"
printf 'first\ncorrect\nlast\n' >"$tmp/expected"
check 3 native checked 0 "$tmp/observed" "$tmp/err" "$tmp/expected"
grep -Fxq '{"kind":"fault checked","message":"exit 0: wrong instead of correct"}' "$tmp/out"
printf 'file:3: runtime error: failed\ntrace\n' >"$tmp/err"
check 3 native sanitized 1 "$tmp/observed" "$tmp/err" "$tmp/expected"
grep -Fxq '{"kind":"fault sanitized","message":"exit 1: runtime error: failed"}' "$tmp/out"
printf 'partial_sum partial_sum\nint main(matches += ' >"$tmp/fixture.c"
check 0 rewrites release "$tmp/fixture.c"
test "$(cat "$tmp/out")" = 'grouped sum, release'
printf 'f1\nf2\nf2\n' >"$tmp/tokens"
check 0 drops f3,f1 "$tmp/tokens"
printf "f1,f2,f3\n['f2']\n" >"$tmp/list"
cmp "$tmp/list" "$tmp/out"
printf '[{"id":"main::f1#s2.assert.1","class":"assert","replayed":1}]' >"$tmp/bad"
check 2 selection arithmetic "$tmp/bad"

# Missing, duplicate and out-of-order records must not produce a report.
printf '{"compiler":"id","driver":null,"sources":{}}' >"$tmp/identity"
printf '{"kind":"ran","message":""}\n' >"$tmp/ran"
: >"$tmp/empty"
for i in 0 1; do
    "$runner" record "$i" 0 - "$tmp/ran" "$tmp/empty" >"$tmp/$i"
done
for pair in '0 0' '1 0' '0 empty'; do
    read -r a b <<<"$pair"
    cat "$tmp/$a" "$tmp/$b" >"$tmp/rows"
    check 2 report data 0 2 60 "$tmp/identity" "$tmp/rows" "$tmp/report" 0
    test ! -e "$tmp/report"
done

compiler="$tmp/fixture compiler"
cp "$here/fixture.sh" "$compiler"
chmod +x "$compiler"
search() {
    local want=$1 code=0
    shift
    bash "$here/../search.sh" --compiler "$compiler" --jobs 2 --report "$tmp/report" "$@" >"$tmp/summary" || code=$?
    test "$code" = "$want"
    test -s "$tmp/report"
}
search 1 --family data --seeds 0 7
grep -Fxq '  2 fault R0099,R0100, first seed 2: first failure' "$tmp/summary"
grep -Fq '"internal E0890": 1' "$tmp/report"
search 0 --family data --seeds 0 7 --expect-fault
grep -Fxq 'control: a fault was found' "$tmp/summary"
search 1 --family data --seeds 0 2 --expect-fault
grep -Fxq 'control: NO fault was found' "$tmp/summary"
search 0 --family arithmetic --seeds 0 4
grep -Fxq 'arithmetic: 2 of 4 programs were proved and ran, with 2 proved claims' "$tmp/summary"
grep -Fxq "  1 refused driver, first seed 2: ['extra']" "$tmp/summary"
search 0 --family collections --seeds -1 2
grep -Fxq 'collections: 3 of 3 programs were proved and ran, with 64 proved claims' "$tmp/summary"
search 0 --family contracts --seeds 5 4
grep -Fxq 'contracts: 0 of 0 programs were proved and ran' "$tmp/summary"
search 0 --family contracts --seeds -1 2 --limit 0
grep -Fq '"timeout": 3' "$tmp/report"
echo 'Checked interpreter and native diagnostics, coverage filters and parallel reports.'
