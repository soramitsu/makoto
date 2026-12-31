#!/bin/sh
# Keep an owned zero-width word array distinct from an unsized borrow.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-u64.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn width(x: &[u64]) -> usize { x.len() }
fn write(x: &mut [u64]) { assert x.len() == 0; }
fn main() {
    let empty: [u64; 0] = [];
    let mut repeated: [u64; 0] = [7u64; 0];
    let value = 8u64;
    let named: [u64; 0] = [value; 0];
    let full: [u64; 1] = [7];
    write(&mut repeated);
    assert empty.len() == 0 && repeated.len() == 0 && named.len() == 0;
    let a = width(&empty);
    let b = width(&repeated);
    let c = width(&named);
    assert a == 0 && b == 0 && c == 0 && full[0] == 7;
}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/empty: \[u64; 0\]/empty: [u64; 1]/' \
        's/empty: \[u64; 0\]/empty: [u64; 65536]/' \
        's/empty: \[u64; 0\]/empty: [u64; false]/' \
        's/empty: \[u64; 0\]/empty: [u64; missing]/' \
        's/empty: \[u64; 0\]/empty/' \
        's/= \[\];/= [1u64];/' \
        's/= \[\];/= [0u8; 0];/' \
        's/= \[\];/= [false; 0];/' \
        's/= \[\];/= [0u64; 1];/' \
        's/\[7u64; 0\]/[7u64; 1]/' \
        's/\[value; 0\]/[missing; 0]/' \
        's/value = 8u64/value = 8usize/' \
        's/let mut repeated/let repeated/' \
        's/width(x: \&\[u64\])/width(x: \&[u64; 0])/' \
        's/write(x: \&mut \[u64\])/write(x: \&mut [u64; 0])/' \
        's/width(x: \&\[u64\])/width(x: \&[usize])/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/empty.len() == 0/empty[0] == 0/' \
        's/repeated.len() == 0/repeated[0] == 7/' \
        's/named.len() == 0/named[0] == value/' \
        's/assert x.len() == 0;/x[0] = 7;/' \
        's/write(\&mut repeated);/repeated[0] = 7;/' \
        's/a == 0/a == 1/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'empty-u64-test passed with 16 refusals and six traps.'
