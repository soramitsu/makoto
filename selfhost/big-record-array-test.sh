#!/bin/sh
# Record equality must compare mathematical array elements, including
# values whose independent allocations have different addresses.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-record-array.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
struct Bounds { pair: [BigInt;2], }
fn read(a: &[BigInt]) -> BigInt {
    if a.len() == 2 { return a[1]; }
    0
}
fn main() -> u8 {
    let a = Bounds { pair: [-1,340282366920938463463374607431768211458] };
    let b = Bounds { pair: [-1,340282366920938463463374607431768211458] };
    let c = Bounds { pair: [-1,340282366920938463463374607431768211459] };
    if a != b { return 1; }
    if b == c { return 2; }
    if a.pair[1] != 340282366920938463463374607431768211458 { return 3; }
    if read(&a.pair) != 340282366920938463463374607431768211458 { return 4; }
    0
}
MKT
sed 's/^struct /#[derive(Copy)] struct /' "$tmp/input" > "$tmp/copy"
for tool do
    for name in input copy;do
        "$tool" < "$tmp/$name" > "$tmp/code.c"
        set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
        if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
        "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/main"
        "$tmp/main"
    done
    for change in 's/pair: \[BigInt;2\]/pair: [BigInt;1]/' 's/fn read(a: \&\[BigInt\])/fn read(a: \&[u64])/;s/return a\[1\];/return 0;/' 's/fn read(a: \&\[BigInt\])/fn read(a: \&mut [BigInt])/;s/let a =/let mut a =/;s/read(\&a.pair)/read(\&mut a.pair)/'
    do
        sed "$change" "$tmp/input" > "$tmp/changed"
        if "$tool" < "$tmp/changed" > /dev/null 2>&1; then exit 1; fi
    done
done
echo 'Big integer record fields passed eight direct checks and three invalid programs.'
