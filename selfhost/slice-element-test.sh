#!/bin/sh
# Reading an element lends its address only to a shared parameter.
# The owner retains all rows after the call.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slice-element.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Shared record slice failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc for $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime diagnostic $1"
}
cat > "$tmp/source" <<'MKT'
struct Node { id: usize, valid: bool }
struct Other { id: usize, valid: bool }
fn read(node: &Node) -> usize {
    if !node.valid { return 0; }
    node.id
}
fn write(node: &mut Node) -> usize {
    node.id = 9;
    node.id
}
fn inspect(nodes: &[Node], i: usize) -> usize {
    let first = read(&nodes[0]);
    let next = read(&nodes[i]);
    first + next
}
fn main() uses alloc {
    let mut nodes: Vec<Node> = vec_new();
    if !vec_try_reserve(&mut nodes, 2) { assert false; }
    vec_push(&mut nodes, Node { id: 5, valid: true });
    vec_push(&mut nodes, Node { id: 13, valid: true });
    let sum = inspect(&nodes, 1);
    assert sum == 18 && nodes[1].id == 13;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/read(node: \&Node)/read(node: \&Other)/'
    reject 's/read(\&nodes\[i\])/read(nodes[i])/'
    reject 's/read(\&nodes\[i\])/read(\&mut nodes[i])/'
    reject 's/read(\&nodes\[i\])/write(\&mut nodes[i])/'
    reject 's/read(\&nodes\[i\])/write(\&nodes[i])/'
    reject 's/read(\&nodes\[i\])/read(\&nodes[false])/'
    reject 's/read(\&nodes\[i\])/read(\&nodes[0u64])/'
    reject 's/read(\&nodes\[i\])/read(\&nodes[0..i])/'
    reject 's/let next =/let stale = nodes[i]; let next =/'
    reject 's/let next =/let stale = \&nodes[i]; let next =/'
    trap_bad 's/inspect(\&nodes, 1)/inspect(\&nodes, 2)/'
    trap_bad 's/read(\&nodes\[0\])/read(\&nodes[2])/'
done
printf 'Shared slice element loans and rejection checks passed.\n'
