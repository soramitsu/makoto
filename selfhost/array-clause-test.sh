#!/bin/sh
# Bracket tracking must preserve every declaration and every checked clause.
set -eu
compiler=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-contract.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod arrays;
fn inline_repeat(byte: u8) -> [u8; 4]
    ensures result == [byte; 4]
    ensures result[1] == byte
{
    [byte; 4]
}
fn main() {
    let zero = arrays::zeros(0);
    assert zero[3] == 0;
    let items = [3u8, 1, 2, 7];
    let by_first = arrays::pick(&items);
    assert by_first == 7;
    let mirrored = inline_repeat(13);
    assert mirrored[0] == 13;
}

#file arrays
pub fn zeros(kind: usize) -> [u8; 4] { [0u8; 4] }
pub fn pick(values: &[u8; 4]) -> u8 { values[values[0] as usize] }

#spec arrays
pub fn zeros(kind: usize) -> [u8; 4]
    ensures kind == 0 ==> result == [0u8; 4]
    ensures result[2] == 0;
pub fn pick(values: &[u8; 4]) -> u8
    requires values[0] < 4
    ensures result == values[values[0] as usize];

MKT
build() {
    "$1" < "$2" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/out.c" -o "$tmp/program"
}
for exe in "$compiler" "$checked"; do
    build "$exe" "$tmp/input"
    "$tmp/program"
done
mutate() {
    sed "$1" "$tmp/input" > "$tmp/edited"
    if cmp -s "$tmp/input" "$tmp/edited"; then echo "Empty mutation $1" >&2; exit 1; fi
}
while IFS= read -r edit; do
    mutate "$edit"
    rc=0
    "$checked" < "$tmp/edited" > "$tmp/out.c" 2>"$tmp/err" || rc=$?
    if [ "$rc" -ne 1 ] || [ ! -s "$tmp/err" ]; then echo "Expected refusal for $edit" >&2;exit 1;fi
done <<'REFUSE'
s/result == \[0u8; 4\]/result == [0u8; 3]/
s/result == \[0u8; 4\]/result == [0u16; 4]/
s/result == \[0u8; 4\]/result == [0u8; 4; 4]/
s/result == \[0u8; 4\]/result == [0u8; 4,]/
s/result == \[0u8; 4\]/result == [0u8; 4 + 1]/
s/result == \[0u8; 4\]/result == [0u8; 4/
s/result == \[0u8; 4\]/result == [0u8; 4]]/
s/result == \[0u8; 4\]/result == [fn; 4]/
s/result == \[0u8; 4\]/result == [0u8; axiom]/
s/result == \[0u8; 4\]/result == [0u8; requires]/
s/result == \[0u8; 4\]/result == [0u8; #spec]/
s/result == \[0u8; 4\]/result == [0u8; assume]/
s/result == \[0u8; 4\]/result == [0u8; 4] requires kind == 0/
s/values\[0\] < 4/values[result as usize] < 4/
s/values\[0\] < 4/values[old(values[0]) as usize] < 4/
s/values\[0\] < 4/values[mut 0] < 4/
s/values\[0\] < 4/values[false] < 4/
s/result == values\[values\[0\] as usize\]/result == values[values[0] as usize/
REFUSE
while IFS= read -r edit; do
    mutate "$edit"
    build "$checked" "$tmp/edited"
    rc=0
    "$tmp/program" > "$tmp/output" 2>&1 || rc=$?
    if [ "$rc" -ne 101 ]; then echo "Expected checked trap for $edit" >&2;exit 1;fi
done <<'TRAPS'
s/ensures result == \[byte; 4\]/ensures result != [byte; 4]/
s/result == \[0u8; 4\]/result != [0u8; 4]/
s/ensures result\[2\] == 0/ensures result[2] != 0/
s/ensures result == values/ensures result != values/
s/ensures result == values\[values\[0\] as usize\]/ensures result == values[values[3] as usize]/
s/requires values\[0\] < 4/requires values[values[0] as usize] < 4/
TRAPS
echo 'Nested index expressions, repeated array contracts, 18 refusals and six traps passed.'
