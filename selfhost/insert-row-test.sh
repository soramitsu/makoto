#!/bin/sh
# Insertion takes ownership even when a fallible callee returns None.
# A successful push transfers the allocation into the outer vector.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-insert-row.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn add(names: &mut Vec<Vec<u8>>, value: Vec<u8>) -> Option<()> uses alloc {
    let room = vec_try_reserve(&mut names, 1);
    if !room { return None; }
    if value.len() == 2 { return None; }
    vec_push(&mut names, value);
    Some(())
}
fn row(byte: u8, twice: bool) -> Option<Vec<u8>> uses alloc {
    let mut data: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut data, 2) { return None; }
    vec_push(&mut data, byte);
    if twice { vec_push(&mut data, byte); }
    Some(data)
}
fn number(xs: &[u8]) -> usize {
    xs[0] as usize
}
fn run(fail: bool) -> Option<usize> uses alloc {
    let mut rows: Vec<Vec<u8>> = vec_new();
    let first = row(7,false)?;
    let second = row(9,fail)?;
    add(&mut rows, first)?;
    add(&mut rows, second)?;
    if rows.len() != 2 { return Some(0); }
    let a = vec_remove(&mut rows, 0);
    let b = vec_remove(&mut rows, 0);
    let n = number(&a) * 10 + number(&b);
    Some(n)
}
fn main() -> u8 uses alloc {
    if run(false) != Some(79) { return 1; }
    if run(true) != None { return 2; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/run"
    "$work/run"
}
reject() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Missing edit $1" >&2; exit 1; fi
    code=0
    "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/log" || code=$?
    if [ "$code" != 1 ] || ! grep -q 'unsupported or invalid' "$work/log"; then
        echo "Expected refusal for $1 (status $code)" >&2
        exit 1
    fi
}
for tool in "$seed" "$checked"; do
    build "$work/input"
    reject 's/let mut rows/let rows/'
    reject 's/add(\&mut rows, first)/add(\&rows, first)/'
    reject 's/add(\&mut rows, first)/add(\&mut rows, \&first)/'
    reject 's/rows, second/rows, first/'
    reject 's/rows, first)?;/rows, first)?; assert first.len() == 1;/'
    reject 's/names, value);/names, value); assert value.len() == 1;/'
    reject 's/names, value);/names, value); vec_push(\&mut names, value);/'
    reject 's/add(\&mut rows, first)?;/for i in 0usize..2usize { add(\&mut rows, first)?; }/'
    reject 's/value: Vec<u8>)/value: Vec<u8>, alias: \&[u8])/;s/rows, first)/rows, first, \&first)/;s/rows, second)/rows, second, \&second)/'
    reject 's/value: Vec<u8>/value: Vec<usize>/'
done
echo 'Fallible row insertion and ten invalid ownership and type controls passed.'
