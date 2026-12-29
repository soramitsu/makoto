#!/bin/sh
set -eu
seed=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extent.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/lib" <<'MKT'
fn paint(dst: &mut [u8]) -> usize {
    if dst.len() > 0 { dst[0] = 42; }
    dst.len()
}
fn tail(dst: &mut [u8], start: usize) -> usize {
    let n = paint(&mut dst[start..dst.len()]);
    n
}
fn length(a: &[u8]) -> usize { a.len() }
fn last_byte(buf: &[u8; 4]) -> u8 { buf[3] }
fn choose(flag: bool) -> u8 {
    let text = if flag { b"A\x42CD" } else { b"wxyz" };
    last_byte(&text)
}
fn with_size(a: &mut [u8], n: usize) {}
fn with_shared(a: &mut [u8], b: &[u8]) {}
fn with_both(a: &mut [u8], b: &mut [u8]) {}
MKT
cat "$tmp/lib" > "$tmp/valid"
cat >> "$tmp/valid" <<'MKT'
fn main() {
    let mut data = [1u8; 3];
    let mut more = [2u8; 4];
    assert choose(true) == 68 && choose(false) == 122;
    let n = tail(&mut data, 1);
    assert n == 2 && data[0] == 1 && data[1] == 42 && data[2] == 1;
    let z = tail(&mut data, 3);
    assert z == 0;
    let k = paint(&mut more[2..more.len()]);
    assert k == 2 && more[2] == 42;
    with_both(&mut data[0..data.len()], &mut more[1..more.len()]);
}
MKT
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/valid" > "$tmp/good.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/good.c" -o "$tmp/good"
    "$tmp/good"
    while IFS= read -r call; do
        cat "$tmp/lib" > "$tmp/bad"
        echo "fn main() { let mut a = [1u8; 3]; let mut b = [2u8; 4]; $call }" >> "$tmp/bad"
        status=0
        "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || status=$?
        if [ "$status" != 1 ]; then echo "Expected refusal of $call" >&2; exit 1; fi
    done <<'CASES'
with_size(&mut a, a.len());
with_size(&mut a[0..a.len()], a.len());
with_size(&mut a[0..a.len()], length(&a));
with_shared(&mut a[1..a.len()], &a);
with_shared(&mut a, &b[0..a.len()]);
with_shared(&mut a[0..2], &b[0..a.len()]);
with_both(&mut a[0..a.len()], &mut a[1..a.len()]);
with_both(&mut a[0..a.len()], &mut b[0..a.len()]);
with_size(&mut a[a.len()..a.len()], 0);
with_size(&mut a[0..length(&a)], 0);
with_size(&mut a[0..a.len() - 1], 0);
with_size(&mut a[0..a.len(1)], 0);
let x = [1u8; 2]; with_size(&mut x[0..x.len()], 0);
let x = if true { b"abcd" } else { b"xyz" }; let n = last_byte(&x);
let x = if false { b"abcde" } else { b"wxyz" }; let n = last_byte(&x);
let x = if true { b"abc" } else { b"xyz" }; let n = last_byte(&x);
let x = if false { b"abcd" } else { b"wxyz" }[0..2]; let n = last_byte(&x);
CASES
done
echo 'Slice bounds, equal-width conditional literals and 17 refusals passed in both modes.'
