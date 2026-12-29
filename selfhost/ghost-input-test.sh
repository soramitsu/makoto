#!/bin/sh
# Restrict integer ghosts to contracts and typed proof arguments.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-input.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
fn mirror(x: usize, ghost index: int, ghost cap: int) -> usize
    requires index >= 0 && index < cap
    requires x == index
    ensures result == index
{
    x
}
fn delegate(x: usize, ghost i: int) -> usize
    requires i == x && i < 8
    ensures result == i
{
    mirror(x, i, 8)
}
fn observed(ghost initial: int) -> bool
    requires initial == 3
    ensures result && initial > 0
{
    true
}
fn main() {
    for i in 0usize..8usize {
        let value = delegate(i, i as int);
        assert value == i;
    }
    let ok = observed(3);
    assert ok;
}
EOF
refuse() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then exit 1; fi
    code=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" != 1 ]; then
        echo "unexpected compiler status $code for $1" >&2
        exit 1
    fi
}
traps() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    "$compiler" < "$tmp/bad" > "$tmp/bad.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/bad.c" -o "$tmp/bad-run"
    code=0
    "$tmp/bad-run" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" != 101 ]; then
        echo "missing trap for $1" >&2
        exit 1
    fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse 's/ghost cap/int cap/'
    refuse 's/ghost i: int/i: int/'
    refuse 's/ghost i: int/ghost i: usize/'
    refuse 's/ghost i: int/ghost ghost i: int/'
    refuse 's/ghost cap: int/ghost index: int/'
    refuse 's/ghost i: int/ghost x: int/'
    refuse 's/ghost i: int/ghost i: int, n: usize/'
    refuse 's/ghost i: int/ghost i: bool/'
    refuse 's/ghost i: int/ghost i: \&int/'
    refuse 's/mirror(x, i, 8)/mirror(x, x, 8)/'
    refuse 's/mirror(x, i, 8)/mirror(x, i, true)/'
    refuse 's/mirror(x, i, 8)/mirror(x, i, x as usize)/'
    refuse 's/mirror(x, i, 8)/mirror(i, i, 8)/'
    refuse 's/mirror(x, i, 8)/mirror(x, i)/'
    refuse 's/mirror(x, i, 8)/mirror(x, i, 8, 9)/'
    refuse 's/mirror(x, i, 8)/mirror(x, missing, 8)/'
    refuse 's/mirror(x, i, 8)/mirror(x, observed(3), 8)/'
    refuse 's/mirror(x, i, 8)/mirror(x, x as int, true as int)/'
    refuse 's/mirror(x, i, 8)/if i == 0 { return 0; } mirror(x, i, 8)/'
    refuse 's/mirror(x, i, 8)/i as usize/'
    refuse 's/mirror(x, i, 8)/let leak = i; mirror(x, i, 8)/'
    refuse 's/let ok = observed(3)/let ok = observed()/'
    refuse 's/let ok = observed(3)/let ok = observed(false)/'
    refuse 's/let ok = observed(3)/let ok = observed(unknown as int)/'
done
compiler=$2
traps 's/mirror(x, i, 8)/mirror(x, i, 7)/'
traps 's/let ok = observed(3)/let ok = observed(2)/'
traps 's/ensures result == i$/ensures result > i/'
echo 'Ghost integers passed direct and forwarded arguments, 24 refusals and three checked traps.'
