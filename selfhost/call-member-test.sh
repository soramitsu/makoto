#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-call-member.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Returned scalar check failed (%s)\n' "$1" >&2; exit 1; }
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
mod reports;
#[derive(Copy)] struct Status { code: u8 }
struct Move { tag: Status, ok: bool }
fn change(v: &mut [u8]) -> Move {
    v[0] += 1;
    Move { tag: Status { code: v[0] }, ok: true }
}
fn private_status(v: &mut [u8]) -> bool { change(&mut v).ok }
fn main() uses alloc {
    let mut v: [u8; 1] = [0];
    let first = change(&mut v).tag.code;
    assert first == 1;
    assert private_status(&mut v);
    assert v[0] == 2;
    let ext: u8 = reports::next(7).n;
    assert ext == 8;
}
#file reports
pub fn next(x: u8) -> Report {
    Report { n: x + 1, local: true }
}
#spec reports
pub struct Report { pub n: u8, local: bool }
pub fn next(x: u8) -> Report
    uses alloc
    requires x < 255;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    mutate 's/reports::next(7)/reports::next(255)/'
    build "$tool" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "Precondition status $code"
    grep -q 'Makoto runtime check failed' "$work/log"
done
reject 's/change(\&mut v).tag.code/change(\&mut v).code/'
reject 's/change(\&mut v).tag.code/change(\&mut v).tag.missing/'
reject 's/change(\&mut v).tag.code/change(\&mut v).tag/'
reject 's/change(\&mut v).ok/change(\&mut v).tag.code/'
reject 's/change(\&mut v).ok/change(\&mut v).ok.ok/'
reject 's/change(\&mut v).ok/change(\&v).ok/'
reject 's/change(\&mut v).ok/change().ok/'
reject 's/reports::next(7).n/reports::next(7).local/'
reject 's/reports::next(7).n/reports::missing(7).n/'
reject 's/reports::next(7).n/reports::next(true).n/'
reject 's/reports::next(7).n/reports::next(7).n()/'
reject 's/fn main() uses alloc/fn main()/'
printf 'Single evaluation of projected record calls, nested members and 12 refusals passed.\n'
