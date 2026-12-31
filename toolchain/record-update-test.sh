#!/bin/sh
# Proof-only updates retain the source sequence and check both indices.
set -eu
test "$#" -ge 1
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-update.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod records;
fn main() {
    let rows = [records::Row { value: 7 }, records::Row { value: 8 }];
    let n = records::inspect(&rows);
    assert n == 9;
    assert rows[1].value == 8;
}
#file records
pub fn inspect(rows: &[Row]) -> usize {
    let z = Row { value: 9 };
    proof { replace(rows@, z); }
    z.value
}
#spec records
#[derive(Copy)]
pub struct Row { pub value: usize }
pub fn inspect(rows: &[Row]) -> usize
    requires rows.len() == 2 && rows[1].value == 8
    ensures result == 9;
example inspect([Row { value: 7 }, Row { value: 8 }]) admits 9;
example inspect([Row { value: 7 }, Row { value: 8 }]) forbids 8;
spec fn selected(rows: Seq<Row>, v: usize) -> bool {
    rows.len() == 2 && rows[1].value == v
}
#proof records
lemma replace(rows: Seq<Row>, z: Row)
    requires rows.len() == 2 && rows[1].value == 8
    ensures selected(rows.update(1, z), z.value)
{
    assert rows.update(1, z)[0] == rows[0];
    assert rows.update(1, z)[1] == z;
    assert rows.update(1, z)[1].value == z.value;
    assert rows.update(1, z)[1].value == z.value && rows.len() == 2;
    assert selected(rows.update(1, z), z.value);
    assert rows[1].value == 8;
}
MKT
build() {
    "$compiler" < "$1" > "$work/output.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/output.c" -o "$work/bin"
}
edit() {
    sed "$1" "$work/input" > "$work/edit"
    if cmp -s "$work/input" "$work/edit"; then echo "Missing edit $1" >&2; exit 1; fi
}
for compiler do
    build "$work/input"
    "$work/bin"
    for change in 's/update(1, z)/update(false, z)/' 's/update(1, z)/update(1, z.value)/' \
        's/update(1, z)/update(1, z, z)/' 's/update(1, z)/update(1)/' \
        's/update(1, z)\[0\]/update(1, z)[true]/' \
        's/update(1, z)\[1\]\.value/update(1, z)[1].missing/' \
        's/selected(rows.update(1, z),/selected(rows.update(1, z).len(),/' \
        's/    z.value$/    rows.update(1, z)[1].value/'; do
        edit "$change"
        rc=0
        "$compiler" < "$work/edit" > "$work/output.c" 2> "$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected compiler refusal for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/selected(rows.update(1, z),/selected(rows.update(2, z),/' \
        's/update(1, z)\[0\]/update(2, z)[0]/' 's/update(1, z)\[0\]/update(1, z)[2]/' \
        's/update(1, z)\[1\] == z/update(1, z)[1] != z/' \
        's/update(1, z)\[1\]\.value == z.value/update(1, z)[1].value != z.value/' \
        's/selected(rows.update(1, z), z.value)/selected(rows.update(1, z), 8)/'; do
        edit "$change"
        build "$work/edit"
        rc=0
        "$work/bin" > "$work/out" 2> "$work/log" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected runtime failure for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Record sequence updates passed with eight refusals and six traps.'
