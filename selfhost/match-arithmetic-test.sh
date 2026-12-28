#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-match-arithmetic.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Arithmetic on match payload fields failed (%s)\n' "$1" >&2; exit 1; }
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
struct Row { start: usize, end: usize }
fn range(n: usize) -> Option<Row> {
    if n == 0 { return None; }
    Some(Row { start: 1, end: n })
}
fn size(n: usize) -> Option<usize> {
    let width = match range(n) {
        Some(row) => row.end - row.start,
        None => { return None; }
    };
    Some(width)
}
fn main() {
    let k = match size(7) { Some(n) => n, None => 0 };
    assert k == 6;
    let none = match size(0) { Some(n) => false, None => true };
    assert none;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
for change in 's/row.end - row.start/row.end - false/' \
    's/row.end - row.start/row.end - 1u8/' \
    's/row.end - row.start/row.bad - 1/' \
    's/row.end - row.start/z.end - 1/' \
    's/None => { return None; }/None => true/' \
    's/Some(width)/Some(row.start)/' \
    's/row.end - row.start/row.end + row.start.missing/'
do
    mutate "$change"
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
echo "Arithmetic on match payload fields passed both modes, 0 traps and 7 refusals."
