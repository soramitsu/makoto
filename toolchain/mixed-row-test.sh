#!/bin/sh
# Infer Copy arrays from call results and local values in source order.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mixed-row.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Band;
use rows::Sample;
use rows::Other;
fn gap(x: Band, n: usize) -> Sample uses io {
    print_uint(n as u64);
    Sample { value: x, count: n }
}
fn main() uses io {
    let low = Band { lo: 1, hi: 3 };
    let mixed = gap(low, 1);
    let log = [gap(low, 2), mixed, mixed, gap(low, 3),];
    let mut sensor = [low; 4];
    let single = [gap(low, 4)];
    let copy = [mixed, gap(low, 5)];
    let proj = [gap(low, 6).value, low];
    let empty = [low; 0];
    let mut field = [mixed.value; 3];
    let pair = [mixed.value, low];
    field[1] = Band { lo: 7, hi: 8 };
    assert field[1].lo == 7 && field[2].lo == 1 && mixed.value.lo == 1;
    assert pair[0].hi == 3 && pair[1].lo == 1;
    sensor[2] = Band { lo: 7, hi: 8 };
    assert log.len() == 4 && log[0].count == 2 && log[1].count == 1 && log[3].count == 3;
    assert sensor.len() == 4 && sensor[2].lo == 7 && low.lo == 1;
    assert single.len() == 1 && single[0].count == 4;
    assert copy.len() == 2 && copy[1].count == 5;
    assert proj[0].hi == 3 && empty.len() == 0;
}
#file rows
#spec rows
#[derive(Copy)]
pub struct Band { pub lo: i64, pub hi: i64 }
#[derive(Copy)]
pub struct Sample { pub value: Band, pub count: usize }
#[derive(Copy)]
pub struct Other { pub lo: i64, pub hi: i64 }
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
    "$work/app" > "$work/output"
    test "$(cat "$work/output")" = 123456
    test "$(grep -c ' = f_[0-9]*_gap(' "$work/code.c")" = 6
    for change in 's/gap(low, 2),/gap(true, 2),/' \
        's/gap(low, 2),/gap(low, 2, 3),/' \
        's/gap(low, 2),/missing(low, 2),/' \
        's/, mixed, mixed,/, low, mixed,/' \
        's/, mixed, mixed,/, mixed, unknown,/' \
        's/, mixed, mixed,/, mixed,, mixed,/' \
        's/gap(low, 3),/gap(low, 3); 4/' \
        's/\[low; 4\]/[low; 1025]/' \
        's/\[low; 4\]/[low; false]/' \
        's/\[low; 4\]/[low; 4,]/' \
        's/\[low; 0\]/[missing; 0]/' \
        's/\[gap(low, 4)\]/[gap(low)]/' \
        's/\[mixed, gap(low, 5)\]/[mixed, low]/' \
        's/\[mixed, gap(low, 5)\]/[mixed, missing]/' \
        's/.value, low\]/.value, Other { lo: 1, hi: 3 }]/' \
        's/gap(low, 6).value/gap(low, 6).missing/' \
        's/gap(low, 6).value/gap(low, 6).value + 1/' \
        's/mixed.value; 3/mixed.missing; 3/' \
        's/mixed.value; 3/mixed.value.x; 3/' \
        's/mixed.value; 3/mixed.value + 1; 3/' \
        's/mixed.value, low/mixed.value, mixed/' \
        's/mixed.value; 3/mixed.value; 1025/' \
        's/pub value: Band/value: Band/' \
        's/let mut sensor/let sensor/' \
        's/fn main() uses io/fn main()/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/log\[3\].count/log[4].count/' \
        's/sensor\[2\] =/sensor[4] =/' \
        's/single\[0\].count/single[1].count/' \
        's/copy\[1\].count == 5/copy[1].count == 1/' \
        's/empty.len() == 0/empty[0].lo == 1/' \
        's/field\[1\] =/field[3] =/' \
        's/pair\[1\].lo/pair[2].lo/' \
        's/proj\[0\].hi == 3/proj[0].hi == 2/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'mixed-row-test passed with 25 refusals and eight traps.'
