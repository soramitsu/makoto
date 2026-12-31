#!/bin/sh
# A qualified Copy element has the same identity in a vector and in
# its borrowed slices. Same-named records in other modules stay distinct.
set -eu
test "$#" -gt 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualified-vector.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod left;
mod right;
fn first(xs: &[left::Node], i: usize) -> usize {
    xs[i].start
}
fn replace(xs: &mut [left::Node], n: usize) {
    xs[0] = left::Node { start: n };
}
fn append(xs: &mut Vec<left::Node>, n: usize) -> Option<()> uses alloc {
    let ok = vec_try_reserve(&mut xs, 1);
    if !ok { return None; }
    vec_push(&mut xs, left::Node { start: n });
    Some(())
}
fn build(i: usize) -> Option<usize> uses alloc {
    let mut nodes: Vec<left::Node> = vec_new();
    append(&mut nodes, 3)?;
    append(&mut nodes, 5)?;
    if left::read(&nodes) != 3 { return Some(0); }
    replace(&mut nodes, 7);
    Some(first(&nodes, i))
}
fn main() uses alloc {
    assert build(0) == Some(7);
    assert build(1) == Some(5);
}
#file left
#[derive(Copy)]
pub struct Node { pub start: usize }
pub fn read(xs: &[Node]) -> usize {
    xs[0].start
}
#file right
#[derive(Copy)]
pub struct Node { pub start: usize }
MKT
compile() {
    "$tool" < "$1" > "$work/out.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$work/out.c" -o "$work/run"
}
mutate() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Unused edit $1" >&2; exit 1; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/log" || rc=$?
    if [ "$rc" != 1 ] || ! grep -q 'unsupported or invalid' "$work/log"; then
        echo "Expected rejection for $1 (status $rc)" >&2
        exit 1
    fi
}
for tool do
    compile "$work/input"
    "$work/run"
    reject 's/let mut nodes: Vec<left/let mut nodes: Vec<right/'
    reject '/fn first/s/left::Node/right::Node/'
    reject '/fn replace/,/^}/s/left::Node/right::Node/'
    reject '/fn append/,/^}/s/left::Node/right::Node/'
    reject 's/pub struct Node/struct Node/'
    reject 's/left::Node/missing::Node/g'
    reject 's/Vec<left::Node>/Vec<left::Node::Other>/'
    reject 's/Vec<left::Node>/Vec<left::Node, usize>/'
    reject 's/Vec<left::Node>/Vec<left::Node/'
    reject 's/\[left::Node\]/[left::Node::Other]/'
    reject 's/let mut nodes/let nodes/'
    reject 's/replace(\&mut nodes/replace(\&nodes/'
    mutate 's/build(1)/build(2)/'
    compile "$work/bad"
    code=0
    "$work/run" > "$work/log" 2>&1 || code=$?
    test "$code" = 101
    grep -q 'Makoto runtime check failed' "$work/log"
done
echo 'Qualified record collections passed twelve refusals and the bounds check.'
