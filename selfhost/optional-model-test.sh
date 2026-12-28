#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-model.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional model results check failed (%s)\n' "$1" >&2; exit 1; }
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
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod rows;
fn main() {
    assert rows::valid(1);
    assert rows::valid(0);
}
#file rows
pub fn valid(n: usize) -> bool {
    let found = select(n);
    match found { None => n == 0, Some(val) => val.offset == n }
}
fn select(n: usize) -> Option<Row>
    ensures result == locate(n)
{
    if n == 0 { return None; }
    return Some(Row { offset: n });
}
#spec rows
#[derive(Copy)]
pub struct Row { pub offset: usize }
spec fn locate(n: usize) -> Option<Row> {
    if n == 0 { None } else { Some(Row { offset: n }) }
}
pub fn valid(n: usize) -> bool ensures result;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for edit in 's/locate(n: usize) -> Option<Row>/locate(n: usize) -> Row/' \
        's/Some(Row { offset: n }) }/Some(1usize) }/' \
        's/offset: n }) }/missing: n }) }/' \
        's/offset: n }) }/offset: false }) }/' \
        's/== locate(n)/== locate(false)/' \
        's/== locate(n)/== locate(n, n)/' \
        's/locate(n: usize) -> Option<Row>/locate(n: usize) -> Option<Missing>/' \
        's/#\[derive(Copy)\]/#[linear]/' \
        's/pub offset: usize/pub offset: Vec<u8>/'
    do
        mutate "$edit"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "$edit"
    done
done
trap_bad 's/offset: n }) }/offset: 0 }) }/'
trap_bad 's/{ None } else/{ Some(Row { offset: 0 }) } else/'
trap_bad 's/== locate(n)/!= locate(n)/'
echo 'Optional record models passed both builds, three traps and nine refusals.'

