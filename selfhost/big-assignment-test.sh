#!/bin/sh
# A fallible assignment to a mathematical integer has to propagate
# absence through an unrelated optional result and release live owners.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-assignment.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
fn exact_double(n: BigInt) -> Option<BigInt> {
    if n == 0 { return None; }
    Some(n+n)
}
fn natural_double(n: BigUint) -> Option<BigUint> {
    if n == 0 { return None; }
    Some(n+n)
}
fn update(input: BigInt, last: BigUint) -> Option<bool> uses alloc {
    let mut row: Vec<BigInt> = vec_new();
    let ok = vec_try_reserve(&mut row,1);
    if !ok { return None; }
    vec_push(&mut row,input);
    let mut current = input;
    let mut top = last;
    current = exact_double(current)?;
    top = natural_double(top)?;
    Some(current == row[0]+input && top == last+last)
}
fn main() -> u8 uses alloc {
    if update(3,4) != Some(true) { return 1; }
    if update(0,4) != None { return 2; }
    if update(3,0) != None { return 3; }
    if update(-340282366920938463463374607431768211461,340282366920938463463374607431768211458) != Some(true) { return 4; }
    0
}
MKT
for tool do
    "$tool" < "$tmp/input" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/main"
    "$tmp/main"
    for change in 's/let mut current/let current/' 's/let mut top/let top/' 's/current = exact_double(current)?/current = natural_double(top)?/' 's/top = natural_double(top)?/top = exact_double(current)?/' 's/current = exact_double(current)?/current += exact_double(current)?/'
    do
        sed "$change" "$tmp/input" > "$tmp/changed"
        if "$tool" < "$tmp/changed" > /dev/null 2>&1; then exit 1; fi
    done
done
echo 'Big integer assignment passed four direct checks and five invalid programs.'
