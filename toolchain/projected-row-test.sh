#!/bin/sh
# Projected Copy rows are checked before a repetition, even at length zero.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-projected-row.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod packets;
use packets::Band;
use packets::Sample;
fn hide() -> Sample uses io {
    print_str("h");
    Sample { tick: 4, value: Band { low: 5, high: 7 } }
}
fn main() uses io {
    let mut tab = [hide().value; 3];
    let none = [hide().value; 0];
    let other = [packets::fresh().sample.value; 2];
    tab[1] = Band { low: 0, high: 1 };
    assert none.len() == 0;
    assert tab[0].low == 5 && tab[1].low == 0 && tab[2].high == 7;
    assert other[0].low == 8 && other[1].high == 9;
}
#file packets
pub fn fresh() -> Packet {
    print_str("p");
    Packet { sample: Sample { tick: 1, value: Band { low: 8, high: 9 } } }
}
#spec packets
#[derive(Copy)]
pub struct Band { pub low: i64, pub high: i64 }
#[derive(Copy)]
pub struct Sample { pub tick: usize, pub value: Band }
#[derive(Copy)]
pub struct Packet { pub sample: Sample }
pub fn fresh() -> Packet uses io;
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
    "$work/app" > "$work/out"
    test "$(cat "$work/out")" = hhp
    test "$(grep -c ' = f_[0-9]*_hide();' "$work/code.c")" = 2
    test "$(grep -c ' = f_[0-9]*_fresh();' "$work/code.c")" = 1
    for change in 's/hide().value; 3/hide(1).value; 3/' \
        's/hide().value; 3/missing().value; 3/' \
        's/hide().value; 3/hide().missing; 3/' \
        's/hide().value; 3/hide().value(); 3/' \
        's/hide().value; 3/hide().value.extra; 3/' \
        's/hide().value; 3/hide().value + 1; 3/' \
        's/hide().value; 3/hide().value; 1025/' \
        's/hide().value; 3/hide().value; false/' \
        's/hide().value; 3/hide().value; 1 + 2/' \
        's/hide().value; 0/hide(1).value; 0/' \
        's/hide().value; 0/hide().missing; 0/' \
        's/hide().value; 0/hide().value(); 0/' \
        's/packets::fresh()/packets::missing()/' \
        's/fresh().sample.value/fresh().value/' \
        's/fresh().sample.value/fresh().sample.none/' \
        's/pub sample: Sample/sample: Sample/' \
        's/let mut tab/let tab/' \
        's/fn main() uses io/fn main()/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/tab\[1\] = Band/tab[3] = Band/' \
        's/tab\[0\].low == 5/tab[0].low == 0/' \
        's/tab\[2\].high/tab[3].high/' \
        's/other\[1\].high/other[2].high/' \
        's/none.len() == 0/none.len() != 0/'; do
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
echo 'projected-row-test passed with 18 refusals and 5 traps.'
