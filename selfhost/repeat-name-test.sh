#!/bin/sh
# Repeat an in-scope scalar name and check that each value is copied.
set -eu
seed=${1:?supply seed compiler}
checked=${2:?supply checked compiler}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-repeat-name.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/program" <<'MKT'
fn pairs(byte: u8) -> u8 {
    let mut repeat = [byte; 2];
    let both = [byte, byte];
    assert repeat == both;
    repeat[0] = 0;
    assert both[0] == byte;
    repeat[1]
}
fn main() uses io {
    let mut original: u8 = 241;
    let explicit: [u8; 3] = [original; 3];
    original = 0;
    assert explicit[2] == 241;
    assert original == 0;
    let a: u16 = 65535;
    let b: u32 = 4294967295;
    let c: u64 = 9223372036854775809;
    let aa = [a; 2];
    let bb = [b; 3];
    let cc = [c; 4];
    assert aa[1] == a;
    assert bb[2] == b;
    assert cc[3] == c;
    print_uint(pairs(explicit[0]) as u64);
}
MKT
reject() {
    sed "$1" "$work/program" > "$work/bad"
    code=0
    "$compiler" < "$work/bad" > "$work/bad.c" 2> "$work/error" || code=$?
    if [ "$code" != 1 ]; then echo "Expected to reject $1" >&2; exit 1; fi
}
for compiler in "$seed" "$checked"; do
    "$compiler" < "$work/program" > "$work/good.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/good.c" -o "$work/good"
    [ "$("$work/good" </dev/null)" = 241 ]
    reject 's/\[byte; 2\]/[unknown; 2]/'
    reject 's/\[byte; 2\]/[repeat; 2]/'
    reject 's/\[byte; 2\]/[byte; 65536]/'
    reject 's/\[original; 3\]/[original; 2]/'
    reject 's/\[u8; 3\]/[u32; 3]/'
    reject 's/let bb =/let bb: [u64; 3] =/'
    # Inferred Boolean arrays are valid. An explicit u32 array still
    # rejects the same initializer and exercises the element type check.
    sed 's/let b: u32 = 4294967295;/let b: bool = true;/' "$work/program" > "$work/bools"
    "$compiler" < "$work/bools" > "$work/bools.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/bools.c" -o "$work/booleans"
    [ "$("$work/booleans" </dev/null)" = 241 ]
    reject 's/let b: u32 = 4294967295;/let b: bool = true;/;s/let bb =/let bb: [u32; 3] =/'
    reject 's/let aa = \[a; 2\];/let aa: [u16; 2] = [b; 2];/'
    reject 's/let cc = \[c; 4\];/let cc: [u64; 4] = [aa; 4];/'
done
echo 'Repeated scalar names and nine scope, type and length controls passed.'
