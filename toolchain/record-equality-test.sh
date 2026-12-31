#!/bin/sh
# Sequence equality compares lengths and every field, including padded records.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-equality-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Row;
use model::Other;
fn inspect(ghost a: Seq<Row>, ghost b: Seq<Row>, ghost c: Seq<Row>, ghost d: Seq<Other>) -> usize
    requires a == b && a != c
{
    let older = Row { live: false, n: 8 };
    let newer = Row { live: true, n: 8 };
    proof {
        assert b == a;
        assert c != b;
        assert a.len() == 2 && c.len() == 1;
        assert b == a.update(1, older);
        assert b.update(1, newer) != a;
        assert a.update(1, newer) == b.update(1, newer);
        assert a[1] == older;
        assert d.len() == 1;
    }
    3
}
fn relay(a: &[Row], b: &[Row], c: &[Row], d: &[Other]) -> usize {
    inspect(a@, b@, c@, d@)
}
fn main() {
    let left = [Row { live: true, n: 7 }, Row { live: false, n: 8 }];
    let right = [Row { live: true, n: 7 }, Row { live: false, n: 8 }];
    let short = [Row { live: true, n: 7 }];
    let other = [Other { live: true, n: 7 }];
    let n = relay(&left, &right, &short, &other);
    assert n == 3;
}
#file model
#spec model
#[derive(Copy)]
pub struct Row { pub live: bool, pub n: usize }
#[derive(Copy)]
pub struct Other { pub live: bool, pub n: usize }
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
    for change in 's/assert b == a;/assert b == d;/' \
        's/assert b == a;/assert d == b;/' \
        's/assert b == a;/assert b == a[0];/' \
        's/assert b == a;/assert b < a;/' \
        's/assert b == a;/assert b == true;/' \
        's/assert b == a;/assert b == missing;/' \
        's/assert b == a;/assert b == a + 1;/' \
        's/a.update(1, older)/a.update(false, older)/' \
        's/a.update(1, older)/a.update(1, older.n)/' \
        's/a.update(1, older)/a.update(1, older, newer)/' \
        's/a.update(1, older)/a.update(1, d[0])/' \
        's/a.update(1, older)/a.update(1, missing)/' \
        's/a.update(1, older)/a.update(1, older).len()/' \
        's/^    3$/    if a == b { return 2; } 3/' \
        's/    inspect(a@/    proof { assert a == b; } inspect(a@/' \
        's/    inspect(a@/    if a == b { return 0; } inspect(a@/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/assert b == a;/assert b != a;/' \
        's/assert c != b;/assert c == b;/' \
        's/a.update(1, older)/a.update(2, older)/' \
        's/b.update(1, newer) != a/b.update(1, newer) == a/' \
        's/a.update(1, newer) == b.update(1, newer)/a.update(1, newer) != b.update(1, newer)/' \
        's/let right = \[Row { live: true, n: 7 }/let right = [Row { live: true, n: 9 }/' \
        's/let right = \[Row { live: true, n: 7 }, Row { live: false/let right = [Row { live: true, n: 7 }, Row { live: true/'; do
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
echo 'record-equality-test passed with 16 refusals and 7 traps.'
