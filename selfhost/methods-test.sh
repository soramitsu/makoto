#!/bin/sh
# A borrowed receiver has the same lifetime and access as a parameter.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-methods.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/methods" <<'MK'
#[derive(Copy)]
struct Point { x: u32, y: u32, }
impl Point {
    fn new(x: u32, y: u32) -> Point {
        Point { x: x, y: y }
    }
    fn get(&self) -> u32 { self.x }
    fn put(&mut self, x: u32) { self.x = x; }
}
fn main() {
    let mut p: Point = Point::new(4, 7);
    let before = Point::get(&p);
    assert before == 4;
    Point::put(&mut p, 11);
    assert Point::get(&p) == 11;
    p.put(13);
    assert p.get() == 13;
}
MK
reject() {
    sed "$1" "$work/methods" > "$work/bad"
    if cmp -s "$work/methods" "$work/bad"; then echo "Missing mutation $1" >&2; exit 1; fi
    rc=0
    "$compiler" < "$work/bad" > "$work/bad.c" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Expected refusal $1" >&2; exit 1; fi
}
for compiler do
    "$compiler" < "$work/methods" > "$work/run.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/run.c" -o "$work/run"
    "$work/run"
    reject 's/p.put(13)/p.put(true)/'
    reject 's/p.put(13)/p.missing(13)/'
    reject 's/p.get()/p.new()/'
    reject 's/p.get()/p.get(2)/'
    reject 's/impl Point/impl Other/'
    reject 's/mut self/self/'
    reject 's/Point::put(\&mut p/Point::put(\&p/'
    reject 's/let mut p/let p/'
    reject 's/self.x = x/self.x = true/'
    reject 's/self.x = x/self.z = x/'
    reject 's/Point::get(\&p)/Point::get(p)/'
    reject 's/Point::put/Point::missing/'
    reject 's/Point::new(4, 7)/Point::new(4)/'
    reject 's/let before/let __mk_receiver/'
    reject 's/fn get(\&self)/fn get(\&self: Point)/'
done
echo 'Associated calls and method receivers passed with 15 refusal controls.'

