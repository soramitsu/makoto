#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-owned-branch.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned branch check failed (%s)\n' "$1" >&2; exit 1; }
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
struct Event { n: u64 }
struct Ticket { n: u64 }
fn produce(n: u64) -> Event { Event { n:n } }
fn run(a: bool, b: bool) -> u64 {
    let root = produce(9);
    let chosen = if a {
        let local = produce(7);
        local
    } else if b {
        let local = produce(11);
        local
    } else {
        produce(13)
    };
    chosen.n + root.n
}
fn limit(p: u64, available: usize) -> bool {
    let count = if p < 20 {
        let offset = p - 2;
        if offset > available as u64 { return false; }
        available as u64 - offset
    } else if p < 40 {
        40 - p
    } else {
        return false;
    };
    count >= 5
}
fn quote(mode: u32, count: usize, span: u64) -> u64 {
    let amount = 16 + if mode == 3 { span } else { count as u64 };
    amount
}
fn main() {
    assert quote(3, 7, 42) == 58;
    assert quote(2, 7, 42) == 23;
    assert limit(5, 8);
    assert !limit(5, 2);
    assert limit(25, 0);
    assert !limit(36, 0);
    assert !limit(45, 20);
    assert run(true, false) == 16;
    assert run(false, true) == 20;
    assert run(false, false) == 22;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/^        local$/        root/'
reject 's/let local = produce(7);/let local = root;/'
reject 's/let local = produce(11);/let local = Ticket { n:11 };/'
reject 's/produce(13)/false/'
reject 's/produce(13)/root/'
reject 's/^        local$/        local.n/'
reject 's/chosen.n + root.n/chosen.n + local.n/'
reject 's/let local = produce(7);/let local = produce(7); let other = local;/'
reject 's/let local = produce(7);/let local = produce(7); return true;/'
reject 's/let local = produce(7);/let local = produce(7); let other = \&local;/'
reject 's/40 - p/false/'
reject 's/40 - p/offset/'
reject 's/40 - p/40u32/'
reject 's/return false;/return 7u8;/'
reject 's/count as u64/count as u32/'
reject 's/16 + if/16u32 + if/'
printf 'Arm-local record transfers, guarded scalar branches and 16 refusals passed.\n'
