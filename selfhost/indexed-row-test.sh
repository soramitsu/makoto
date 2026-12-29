#!/bin/sh
# Index a Copy row once, including a repeat of width zero.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indexed-row.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Band;
use rows::Visit;
fn spot(i: usize) -> usize uses io {
    print_uint(i as u64);
    i
}
fn view(path: &[Visit]) -> usize {
    let repeated = [path[1]; 2];
    repeated[1].state
}
fn main() uses io {
    let a = Band { lo: 0, hi: 4 };
    let b = Band { lo: 5, hi: 7 };
    let mut path = [Visit { state: 0, saved: a }, Visit { state: 1, saved: b }];
    let mut work = [path[spot(0)]; 3];
    let empty = [path[spot(1)]; 0];
    let pair = [path[spot(1)], path[spot(0)]];
    path[0] = Visit { state: 9, saved: b };
    work[1] = Visit { state: 7, saved: b };
    assert work[0].state == 0 && work[1].state == 7 && work[2].state == 0;
    assert view(&path) == 1;
    assert empty.len() == 0 && pair[1].state == 0 && pair[0].state == 1;
}
#file rows
#spec rows
#[derive(Copy)]
pub struct Band { pub lo: i64, pub hi: i64 }
#[derive(Copy)]
pub struct Visit { pub state: usize, pub saved: Band }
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
    test "$(cat "$work/out")" = 0110
    test "$(grep -c ' = f_[0-9]*_spot(' "$work/code.c")" = 4
    for change in 's/path\[spot(0)\]; 3/path[true]; 3/' \
        's/path\[spot(0)\]; 3/path[]; 3/' \
        's/path\[spot(0)\]; 3/path[0..1]; 3/' \
        's/path\[spot(0)\]; 3/path[missing]; 3/' \
        's/path\[spot(0)\]; 3/missing[0]; 3/' \
        's/path\[spot(0)\]; 3/path[spot()]; 3/' \
        's/path\[spot(0)\]; 3/path[spot(false)]; 3/' \
        's/path\[spot(0)\]; 3/path[0].missing; 3/' \
        's/path\[spot(0)\]; 3/path[0]; 1025/' \
        's/path\[spot(0)\]; 3/path[0]; false/' \
        's/path\[spot(1)\]; 0/path[missing]; 0/' \
        's/path\[spot(1)\]; 0/path[true]; 0/' \
        's/\[path\[spot(1)\], path\[spot(0)\]\]/[path[1], a]/' \
        's/let mut work/let work/' \
        's/fn main() uses io/fn main()/' \
        's/fn view(path: \&\[Visit\])/fn view(ghost path: Seq<Visit>)/; s/view(\&path)/view(path)/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/path\[1\]; 2/path[2]; 2/' \
        's/path\[spot(0)\]; 3/path[spot(2)]; 3/' \
        's/path\[spot(1)\]; 0/path[spot(2)]; 0/' \
        's/path\[spot(1)\], path/path[spot(2)], path/' \
        's/work\[0\].state == 0/work[0].state == 9/' \
        's/work\[1\] = Visit/work[3] = Visit/' \
        's/pair\[0\].state == 1/pair[0].state == 0/'; do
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
echo 'indexed-row-test passed with 16 refusals and seven traps.'
