#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-call-copy.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Inline record projections of Copy results failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() {
    let n = check::load(7);
    assert n == 7;
}
#file check
fn row(n: usize) -> Row {
    Row { id: 4, span: Span { start: n, end: n } }
}
fn valid(value: Span, n: usize) -> bool {
    value.start == n && value.end == n
}
pub fn load(n: usize) -> usize {
    if row(n).id == 4 && valid(row(n).span, n) { return n; }
    0
}
#spec check
#[derive(Copy)]
struct Span { start: usize, end: usize }
#[derive(Copy)]
struct Row { id: usize, span: Span }
pub fn load(n: usize) -> usize requires n == 7 ensures result == n;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
for change in 's/valid(row(n).span/valid(row(n).missing/' \
    's/valid(row(n).span/valid(row(n).id/' \
    's/valid(row(n).span/valid(row(n).span.start/' \
    's/valid(row(n).span/valid(row(n).span()/' \
    's/valid(row(n).span/valid(row(false).span/' \
    's/valid(row(n).span/valid(row(n).span[0]/' \
    's/valid(row(n).span/valid(\&row(n).span/' \
    's/valid(row(n).span/valid(row(n).span.bad/'
do
    mutate "$change"
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
echo "Inline record projections of Copy results passed both modes, 0 traps and 8 refusals."
