#!/bin/sh
# Reborrow one signed range and preserve its caller's other elements.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-i64-range.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn read(values: &[i64], i: usize) -> i64 {
    values[i]
}
fn length(values: &mut [i64]) -> usize {
    values.len()
}
fn change(range: &mut [i64])
    requires range.len() == 2 && range[0] == -7
    ensures range[0] == 8 && range[1] == old(range)[1]
{
    range[0] = 8;
}
fn use_range(values: &mut [i64], start: usize, end: usize) {
    change(&mut values[start..end]);
    let empty = length(&mut values[4..4]);
    assert empty == 0;
}
fn consume(a: &mut [i64], b: &[i64]) { a[0] = b[0]; }
fn main() {
    let mut cells: [i64;4] = [i64::MIN, -7, -4, i64::MAX];
    use_range(&mut cells, 1, 3);
    let v = read(&cells[1..3], 0);
    assert v == 8 && cells[0] == i64::MIN && cells[2] == -4 && cells[3] == i64::MAX;
}
MKT
build() {
    "$compiler" < "$1" > "$work/output.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/output.c" -o "$work/bin"
}
mutate() {
    sed "$1" "$work/input" > "$work/edit"
    if cmp -s "$work/input" "$work/edit"; then echo "Missing edit $1" >&2; exit 1; fi
}
for compiler do
    build "$work/input"
    "$work/bin"
    for change in 's/let mut cells/let cells/' 's/values: \&mut \[i64\], start/values: \&[i64], start/' \
        's/change(\&mut values/change(\&values/' 's/read(\&cells/read(\&mut cells/' \
        's/\[start\.\.end\]/[start..false]/' 's/\[start\.\.end\]/[start]/' \
        's/change(\&mut values\[start\.\.end\])/consume(\&mut values[start..end], \&values[0..1])/' \
        's/\[start\.\.end\]/[start..end]..end/'; do
        mutate "$change"
        rc=0
        "$compiler" < "$work/edit" > "$work/output.c" 2> "$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/cells, 1, 3/cells, 3, 1/' 's/cells, 1, 3/cells, 1, 5/' \
        's/4\.\.4/5..5/' 's/read(\&cells\[1\.\.3\], 0)/read(\&cells[1..3], 2)/' \
        's/range\[1\] == old/range[1] != old/'; do
        mutate "$change"
        build "$work/edit"
        rc=0
        "$work/bin" > "$work/out" 2> "$work/log" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected runtime failure for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Signed slice ranges passed with eight refusals and five traps.'
