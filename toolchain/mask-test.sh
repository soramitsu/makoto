#!/bin/sh
# Run the original mask program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${MASK_SRC:-"$here/../examples/mask/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mask.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
    if [ "$expected" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/err"; fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

sh "$here/input.sh" "$src" mask > "$tmp/input"
printf '61455\n61680\n' > "$tmp/expected"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run mask 0
    cmp "$tmp/expected" "$tmp/out"
    run mask-tests 0 -DMAKOTO_TEST
    [ ! -s "$tmp/out" ]

    # A lemma's assertions, its preconditions and the claims it checks at
    # exit are evaluated on each call. Hints never bypass those checks.
    for mutation in 's/== x by bits/!= x by bits/' 's/) == x$/) != x/' 's/ensures toggled/requires x == 0 ensures toggled/'; do
        sed "$mutation" "$tmp/input" > "$tmp/changed"
        if cmp -s "$tmp/input" "$tmp/changed"; then exit 1; fi
        "$compiler" < "$tmp/changed" > "$tmp/program.c"
        run "$mutation" 101
        [ ! -s "$tmp/out" ]
    done
done
sed 's/ensures result ==/ensures result !=/' "$tmp/input" | "$checked" > "$tmp/program.c"
run toggle-contract 101
[ ! -s "$tmp/out" ]

for mutation in \
    's/by bits/by unknown/' \
    's/pub lemma/lemma/' \
    's/pub lemma/pub fn/' \
    's/0b101)/0b102)/' \
    's/#proof mask/#proof other/' \
    's/toggle_twice(w, 0xFF)/toggle_twice(w, true)/' \
    's/    proof {/    {/' \
    's/    assert (x/    println(); assert (x/' \
    's/    assert (x/    assert 3; assert (x/' \
    's/    toggle_twice(w/    toggle(w/'
do
    sed "$mutation" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then exit 1; fi
    reject "$mutation" "$(cat "$tmp/changed")"
done
reject overflow 'fn main() { let x: u8 = 0b100000000; }'
reject digit 'fn main() { let x: u8 = 0b; }'
reject suffix 'fn main() { let x: u8 = 0b101u80; }'
printf 'Makoto mask, binary literal and lemma runtime tests passed\n'
