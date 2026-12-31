#!/bin/sh
# Borrow a fixed Copy array only for the duration of a ghost call.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-ghost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Band;
use rows::Visit;
use rows::Other;
fn wide() -> Band {
    Band { lo: -2, hi: 4 }
}
fn blank() -> Visit {
    Visit { state: 1, saved: wide() }
}
fn inspect(out: &mut [Visit], n: usize, ghost v: Seq<Visit>, ghost b: Seq<Band>) -> usize {
    out[0] = blank();
    proof {
        assert v.len() == n && b.len() == n;
        if n > 0 {
            assert v[0].state == 7 && v[0].saved == b[0] && b[0].hi == 4;
        }
    }
    n
}
fn written(out: &mut [Visit]) -> usize {
    out[0] = blank();
    2
}
fn main() {
    let mut path = [blank(); 2];
    let mut sensor = [wide(); 2];
    let mut other = [blank(); 2];
    path[0] = Visit { state: 7, saved: wide() };
    sensor[1] = Band { lo: 3, hi: 9 };
    let n = inspect(&mut other, 2, path, sensor);
    assert n == 2 && other[0].state == 1 && path[0].state == 7;
    let listed: [Band; 2] = [wide(), wide()];
    let k = inspect(&mut other, 2, path, listed);
    assert k == 2;
    let voids = [blank(); 0];
    let empty = [wide(); 0];
    let zero = inspect(&mut other, 0, voids, empty);
    assert zero == 0;
}
#file rows
#spec rows
#[derive(Copy)]
pub struct Band { pub lo: i64, pub hi: i64 }
#[derive(Copy)]
pub struct Visit { pub state: usize, pub saved: Band }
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
    "$work/app"
    for change in 's/2, path, sensor/2, path@, sensor/' \
        's/2, path, sensor/2, path, sensor@/' \
        's/2, path, sensor/2, \&path, sensor/' \
        's/2, path, sensor/2, path[0], sensor/' \
        's/2, path, sensor/2, path[0..2], sensor/' \
        's/2, path, sensor/2, sensor, path/' \
        's/2, path, sensor/2, path, path/' \
        's/2, path, sensor/2, missing, sensor/' \
        's/2, path, sensor/2, path, sensor, 7/' \
        's/2, path, sensor/2, other, sensor/' \
        's/2, path, sensor/written(\&mut path), path, sensor/' \
        's/2, path, sensor/written(\&mut path[0..1]), path, sensor/' \
        's/0, voids, empty/0, empty, voids/' \
        's/let empty = \[wide(); 0\]/let empty = [Other { lo: -2, hi: 4 }; 0]/' \
        's/let listed: \[Band; 2\]/let listed: [Band; 1]/' \
        's/ghost b: Seq<Band>/b: Seq<Band>/' \
        's/ghost v: Seq<Visit>/v: Seq<Visit>/' \
        's/^    n$/    v.len()/' \
        's/^    n$/    v[0].state/' \
        's/^    2$/    let extra = [blank(); 2]; let b = [wide(); 2]; inspect(\&mut extra, 2, out, b)/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/2, path, sensor/1, path, sensor/' \
        's/0, voids, empty/1, voids, empty/' \
        's/v\[0\].state == 7/v[0].state == 1/' \
        's/v\[0\].state == 7/v[2].state == 7/' \
        's/v\[0\].saved == b\[0\]/v[0].saved != b[0]/' \
        's/b\[0\].hi == 4/b[2].hi == 4/' \
        's/sensor\[1\] = Band/sensor[0] = Band/' \
        's/out\[0\] = blank()/out[2] = blank()/'; do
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
echo 'fixed-ghost-test passed with 20 refusals and eight traps.'
