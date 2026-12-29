#!/bin/sh
# Returned index arrays own their elements, including across a checked wrapper.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-returns.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/input" <<'MKT'
fn pair(a: usize, b: usize) -> [usize;2]
    ensures result[0] <= result[1]
{
    if a <= b { return [a,b]; }
    [b,a]
}
fn bounds(a: usize, b: usize) -> [usize;2] {
    let indices = pair(a, b);
    indices
}
fn zero() -> [usize;2] {
    [0usize,0]
}
fn main() uses io {
    let mut left = bounds(7, 5);
    let right: [usize;2] = pair(3, 4);
    let first = left[0];
    assert first == 5 && left[1] == 7;
    left[0] = right[1];
    assert right[0] == 3 && left[0] == 4;
    let zeros = zero();
    assert zeros.len() == 2 && zeros[0] == 0 && zeros[1] == 0;
    print_str("indices");
}
MKT
build() {
    "$tool" < "$1" > "$tmp/example.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/example.c" -o "$tmp/run"
}
for tool do
    build "$tmp/input"
    test "$("$tmp/run")" = indices
    for edit in 's/return \[a,b\]/return [a]/' \
        's/\[b,a\]/[b,a,b]/' \
        's/    indices$/    [0u64,1u64]/' \
        's/right: \[usize;2\]/right: [usize;1]/' \
        's/right: \[usize;2\]/right: [u64;2]/' \
        's/-> \[usize;2\]/-> \&[usize;2]/' \
        's/\[0usize,0\]/[0usize,false]/' \
        's/-> \[usize;2\]/-> [usize;65536]/'
    do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Invalid index array accepted for $edit" >&2
            exit 1
        fi
    done
    sed 's/let first = left\[0\]/let first = left[2]/' "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101
done
echo 'Checked returned index arrays, eight invalid shapes and a bounds trap.'
