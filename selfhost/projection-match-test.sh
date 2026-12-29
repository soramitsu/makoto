#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-projection-match.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Projection match check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod rows;
use rows::Item;
use rows::Mode;
fn run(flag: bool) -> usize {
    let option = Some(rows::make(9));
    let original = rows::make(4);
    let chosen = if flag { original } else {
        match option {
            Some(x) => x,
            None => rows::make(1),
        }
    };
    let code = match chosen.mode {
        Mode::High => 10usize,
        Mode::Low => 20usize,
    };
    let mut extra: usize = 0;
    let encoded = match option {
        Some(x) => {
            extra = x.count;
            let y = rows::encode(chosen.count);
            y
        },
        None => {
            let z = rows::encode(3);
            z
        },
    };
    let n = match encoded { Some(v) => v, None => { return 0; } };
    n + code + extra
}
fn main() {
    assert run(false) == 29;
    assert run(true) == 34;
}
#file rows
#[derive(Copy)]
pub enum Mode { High, Low }
#[derive(Copy)]
pub struct Item { pub mode: Mode, pub count: usize }
pub fn make(n: usize) -> Item {
    if n >= 9 { return Item { mode:Mode::High, count:n }; }
    Item { mode:Mode::Low, count:n }
}
pub fn encode(n: usize) -> Option<usize> {
    Some(n + 1)
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Some(x) => x,/Some(x) => x.count,/'
reject 's/None => rows::make(1)/None => false/'
reject 's/match chosen.mode/match chosen.no/'
reject 's/match chosen.mode/match chosen.count/'
reject 's/Mode::Low => 20usize/Mode::High => 20usize/'
reject 's/Mode::Low => 20usize/Mode::Low => 20u32/'
reject 's/pub mode:/mode:/'
reject 's/let z = rows::encode(3)/let z = false/'
reject 's/let y = rows::encode(chosen.count)/let y = rows::bad(chosen.count)/'
reject 's/let z = rows::encode(3)/let z = y/'
reject 's/Some(rows::make(9))/Some(rows::make(true))/'
reject 's/Some(rows::make(9))/Some(rows::missing(9))/'
printf 'Conditional Copy records, projected matches, arm locals and 12 refusals passed.\n'
