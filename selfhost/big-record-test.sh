#!/bin/sh
# Compare independently allocated BigInt fields by value. Reborrow
# a scalar record from a slice only for the duration of a call.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-record.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/numeric" <<'MKT'
struct Pair { low: BigInt, high: BigUint }
fn less(a: &Pair,b: &Pair) -> bool {
    a.low < b.low && a.high < b.high
}
fn main() -> u8 {
    let a = Pair { low:-340282366920938463463374607431768211459,high:340282366920938463463374607431768211458 };
    let b = Pair { low:-340282366920938463463374607431768211459,high:340282366920938463463374607431768211458 };
    let c = Pair { low:340282366920938463463374607431768211459,high:340282366920938463463374607431768211459 };
    if !less(&a,&c) { return 1; }
    if less(&a,&b) { return 2; }
    if a.low != -340282366920938463463374607431768211459 { return 3; }
    if b.high != 340282366920938463463374607431768211458 { return 4; }
    if a != b { return 5; }
    if b == c { return 6; }
    0
}
MKT
cat > "$tmp/optional" <<'MKT'
struct Pair { low: Option<BigInt>, high: Option<BigUint> }
fn main() -> u8 {
    let a = Pair { low:Some(-340282366920938463463374607431768211459),high:Some(340282366920938463463374607431768211458) };
    let b = Pair { low:Some(-340282366920938463463374607431768211459),high:Some(340282366920938463463374607431768211458) };
    let c = Pair { low:None,high:Some(340282366920938463463374607431768211458) };
    if a != b { return 1; }
    if b == c { return 2; }
    let d = Pair { low:Some(340282366920938463463374607431768211459),high:Some(340282366920938463463374607431768211458) };
    if a == d { return 3; }
    let e = Pair { low:Some(-340282366920938463463374607431768211459),high:Some(340282366920938463463374607431768211457) };
    if a == e { return 4; }
    0
}
MKT
cat > "$tmp/rows" <<'MKT'
struct Point { x: BigUint, y: BigUint }
struct Count { value: usize }
fn step(counter: &mut Count) -> usize {
    counter.value += 1;
    counter.value
}
fn on_right(a: &Point) -> bool { a.y == 3 }
fn shared(rows: &[Point]) -> bool {
    if rows.len() < 2 { return false; }
    let mut count = Count { value:0 };
    let ok = on_right(&rows[step(&mut count)]);
    ok && count.value == 1
}
fn before(a: &Point,b: &Point) -> bool {
    a.x * b.y < b.x * a.y
}
fn place(rows: &mut [Point]) -> Option<Point> {
    if rows.len() < 2 { return None; }
    let i = 0usize;
    if before(&rows[i+1],&rows[i]) { slice_swap(&mut rows, i, i+1); }
    let x = rows[i].x;
    let y = rows[i+1].y;
    Some(Point { x:x,y:y })
}
fn main() -> u8 uses alloc {
    let mut rows: Vec<Point> = vec_new();
    let room = vec_try_reserve(&mut rows,2);
    if !room { return 1; }
    vec_push(&mut rows,Point { x:2,y:1 });
    vec_push(&mut rows,Point { x:1,y:3 });
    if !shared(&rows) { return 4; }
    let good = match place(&mut rows) { Some(row) => row.x == 1 && row.y == 1, None => false, };
    if !good { return 3; }
    if rows[0].x != 1 || rows[1].y != 1 { return 2; }
    0
}
MKT
sed 's/before(\&rows\[i+1\]/before(\&rows[i+2]/' "$tmp/rows" > "$tmp/bounds"
sed 's/before(\&rows\[i+1\]/before(\&rows[true]/' "$tmp/rows" > "$tmp/index"
sed 's/fn before(a: \&Point/fn before(a: \&mut Point/' "$tmp/rows" > "$tmp/exclusive"
sed -e 's/fn before(a: \&Point,b: \&Point)/fn before(a: \&Point,b: \&mut [Point])/' -e 's/a.x \* b.y < b.x \* a.y/a.x < b[0].x/' -e 's/,\&rows\[i\])/,\&mut rows)/' "$tmp/rows" > "$tmp/alias"
sed 's/x:2,y:1/x:-2,y:1/' "$tmp/rows" > "$tmp/sign"
echo 'struct Other { x: BigUint, y: BigUint }' > "$tmp/nominal"
sed 's/fn before(a: \&Point/fn before(a: \&Other/' "$tmp/rows" >> "$tmp/nominal"
# The index may have effects. Check its type, the complete borrow
# and all competing loans before borrowing the indexed element.
sed 's/step(\&mut count)/step(\&mut count)+1/' "$tmp/rows" > "$tmp/shared_bounds"
sed 's/step(\&mut count)/step(\&mut count)==1/' "$tmp/rows" > "$tmp/shared_type"
sed 's/step(\&mut count)/step(\&mut count)..2/' "$tmp/rows" > "$tmp/shared_range"
sed 's/step(\&mut count)/step(\&mut count)+step(\&mut count)/' "$tmp/rows" > "$tmp/shared_alias"
sed 's/on_right(\&rows/on_right(\&mut rows/' "$tmp/rows" > "$tmp/shared_mut"
for tool do
    for name in numeric optional rows bounds shared_bounds; do
        "$tool" < "$tmp/$name" > "$tmp/code.c"
        set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
        if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
        "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/main"
        if test "$name" = bounds || test "$name" = shared_bounds; then
            rc=0
            "$tmp/main" > "$tmp/log" 2>&1 || rc=$?
            test "$rc" = 101
            grep -qx 'Makoto runtime check failed' "$tmp/log"
        else
            "$tmp/main"
        fi
    done
    for name in index exclusive alias sign nominal shared_type shared_range shared_alias shared_mut; do
        if "$tool" < "$tmp/$name" > /dev/null 2>&1; then
            echo "accepted invalid $name program" >&2
            exit 1
        fi
    done
done
echo 'Big integer field comparisons and slice reborrows passed three programs, two bounds failures and nine source rejections.'
