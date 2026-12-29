#!/bin/sh
# Preserve ghost sequence identity and restrict its use to contracts and proofs.
set -eu
test "$#" -ge 1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-rows.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod records;
fn main() {
    let rows = [records::Row { value: 7 }, records::Row { value: 8 }];
    let n = records::call(&rows, 1);
    assert n == 2;
}
#file records
fn inspect(n: usize, ghost refs: Seq<Row>, ghost k: int) -> usize
    requires k == n + 1 && refs.len() == 2
    ensures result == 2
{
    proof { assert refs.len() == 2; }
    2
}
pub fn call(data: &[Row], i: usize) -> usize {
    inspect(i, data@, i + 1)
}
#spec records
#[derive(Copy)]
pub struct Row { pub value: usize }
pub fn call(data: &[Row], i: usize) -> usize
    requires data.len() == 2 && i < 2
    ensures result == 2;
example call([Row { value: 7 }, Row { value: 8 }], 1) admits 2;
example call([Row { value: 7 }, Row { value: 8 }], 1) forbids 1;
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
    for change in 's/ghost refs:/refs:/' 's/ghost k: int/k: int/' 's/Seq<Row>/Seq<usize>/' \
        's/Seq<Row>/\&[Row]/' 's/data@/data/' 's/data@/\&data/' 's/data@/data@@/' \
        's/data@/i@/' 's/inspect(i, data@, i + 1)/inspect(i, data@, i + true)/' \
        's/^    2$/    refs.len()/' 's/proof { assert/let size = refs.len(); proof { assert/' \
        's/    2$/    if refs.len() == 1 { return 1; } 2/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/inspect(i, data@, i + 1)/inspect(i, data@, i + 2)/' \
        's/assert refs.len() == 2/assert refs.len() == 1/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Ghost rows passed with 12 refusals and two traps.'
