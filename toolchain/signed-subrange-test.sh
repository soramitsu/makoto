#!/bin/sh
# Check half-open, immutable proof views over a signed word sequence.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed-subrange.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
fn main() {
    let mut pool: [i64; 4] = [i64::MIN, -7, 3, i64::MAX];
    let row: [i64; 2] = [-7, 3];
    let ok = rows::sample(&mut pool, &row);
    assert ok;
}
#file rows
pub fn sample(pool: &mut [i64], row: &[i64]) -> bool {
    assert row@ == pool@.subrange(1, 3);
    assert pool@.subrange(1, 3) == row@;
    assert pool@.subrange(1, 2) != row@;
    assert pool@.subrange(4, 4) == row@.subrange(0, 0);
    assert same(pool, row, 1, 2);
    proof { window(pool, row, 1); }
    true
}
#spec rows
spec fn exact(seq: Seq<i64>, row: Seq<i64>) -> bool {
    seq == row
}
spec fn same(p: Seq<i64>, row: Seq<i64>, k: int, n: int) -> bool {
    let x = p.subrange(k, k + n);
    x.len() == n && x[1] == row[1] && x == row && exact(p.subrange(k, k + n), row)
        && p.subrange(0, 1)[0] == i64::MIN && p.subrange(k + n, p.len())[0] == i64::MAX
        && p.subrange(k, k + n).len() == n
}
pub fn sample(pool: &mut [i64], row: &[i64]) -> bool ensures result;
#proof rows
lemma window(pool: Seq<i64>, row: Seq<i64>, start: int)
    requires start >= 0 && start + row.len() <= pool.len()
    ensures row == pool.subrange(start, start + row.len())
{
    let cut = pool.subrange(start, start + row.len());
    assert cut.len() == row.len();
    assert forall |j in 0..row.len()| row[j] == cut[j];
}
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
    for change in 's/let x = p.subrange(k, k + n)/let x = p.subrange(k)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(k, k + n, n)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(k,)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(true, k + n)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(k, false)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(k, missing)/' \
        's/let x = p.subrange/let x = p@.subrange/' \
        's/let x = p.subrange/let x = n.subrange/' \
        's/let x = p.subrange/let x = q.subrange/' \
        's/pool@.subrange(1, 3)/pool.subrange(1, 3)/' \
        's/assert row@ ==/assert row ==/' \
        's/assert row@ ==/assert row@ <=/' \
        's/assert row@ ==/assert row@@ ==/' \
        's/exact(p.subrange(k, k + n)/exact(p.subrange(true, k + n)/' \
        's/exact(p.subrange(k, k + n)/exact(p.subrange(k, k + n)[0]/' \
        's/seq: Seq<i64>/seq: Seq<u8>/' \
        's/p.subrange(0, 1)\[0\]/p.subrange(0, 1)[false]/' \
        's/p.subrange(0, 1)\[0\]/p.subrange(0, 1)[0, 1]/' \
        's/p.subrange(0, 1)\[0\]/p.subrange(0, 1)[0].missing/' \
        's/p.subrange(k, k + n).len()/p.subrange(k, k + n).len(0)/' \
        's/p.subrange(k, k + n).len()/p.subrange(k, k + n).other()/' \
        's/x == row/x == row[0]/' \
        's/p.subrange(k, k + n).len() == n/(forall |p in 0..1| p.subrange(k, k + n).len() == n)/' \
        's/^    true$/    pool@.subrange(1, 3) == row@/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/let x = p.subrange(k, k + n)/let x = p.subrange(k + n, k)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(-1, k + n)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(0, k - 2)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(k, p.len() + 1)/' \
        's/let x = p.subrange(k, k + n)/let x = p.subrange(0, usize::MAX + 1)/' \
        's/p.subrange(0, 1)\[0\]/p.subrange(0, 1)[1]/' \
        's/p.subrange(0, 1)\[0\]/p.subrange(0, 1)[-1]/' \
        's/p.subrange(0, 1)\[0\]/p.subrange(0, 0)[0]/' \
        's/\[-7, 3\]/[-6, 3]/' \
        's/pool@.subrange(1, 2) !=/pool@.subrange(1, 2) ==/' \
        's/pool@.subrange(4, 4) ==/pool@.subrange(4, 4) !=/' \
        's/seq == row/seq != row/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'signed-subrange-test passed with 24 refusals and 12 traps.'
