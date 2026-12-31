#!/bin/sh
# Every sibling descends from the same parent. Changing a record value
# must not make an equal or larger budget look like progress.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-budget.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/good" <<'MKT'
#[derive(Copy)]
struct Limit { max: usize, signed: i64, active: bool }
fn tree(lim: Limit, depth: usize) -> usize
    ensures result > 0
    decreases lim.max - depth
{
    if depth == lim.max { return 1; }
    return tree(lim, depth + 1) + tree(lim, depth + 1);
}
fn count(max: u64, i: u64) -> u64
    decreases max - i
    ensures result == max
{
    if i == max { return i; }
    return count(max, i + 1);
}
fn main() {
    let lim = Limit { max: 5, signed: -1, active: true };
    assert tree(lim, 0) == 32;
    assert count(4, 0) == 4;
}
MKT
run() {
    "$compiler" < "$tmp/test" > "$tmp/test.c"
    cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/program"
    status=0
    "$tmp/program" > "$tmp/out" 2>&1 || status=$?
    if [ "$status" != "$1" ]; then echo "Budget check failed ($status)" >&2; exit 1; fi
}
for compiler do
    cp "$tmp/good" "$tmp/test"
    run 0
    for mutation in 's/tree(lim, depth + 1)/tree(lim, depth)/' \
        's/count(max, i + 1)/count(max + 1, i + 1)/' \
        's/count(max, i + 1)/count(max + 2, i + 1)/' \
        's/tree(lim, 0)/tree(lim, 6)/' 's/count(4, 0)/count(4, 5)/'; do
        sed "$mutation" "$tmp/good" > "$tmp/test"
        run 101
    done
    for measure in 'lim.missing' 'lim.signed' 'lim.active' 'lim' 'depth.max' \
        'lim.max - unknown' 'lim.max - lim' 'lim.max - 1' 'lim.max - depth - depth' \
        'lim.max + depth' 'lim.max - depth.max' 'lim.max -' 'lim.max()'; do
        sed "s/decreases lim.max - depth/decreases $measure/" "$tmp/good" > "$tmp/test"
        status=0
        "$compiler" < "$tmp/test" > "$tmp/refusal.c" 2> "$tmp/errors" || status=$?
        if [ "$status" != 1 ]; then echo "Invalid budget accepted ($measure)" >&2; exit 1; fi
    done
done
echo 'Recursive record budgets passed with five traps and thirteen refusals.'
