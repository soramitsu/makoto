#!/bin/sh
# Keep all scalar updates inside a live and in-bounds record owner.
# Loss of the target between the RHS and write must be detected.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-member.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar member update failed (%s)\n' "$1" >&2; exit 1; }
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
struct Node {
    count: usize,
    first: usize,
    visited: bool,
}
struct Graph {
    nodes: Vec<Node>,
    links: Vec<usize>,
}
fn create(n: usize) -> Option<Graph> uses alloc {
    let mut nodes: Vec<Node> = vec_new();
    let mut links: Vec<usize> = vec_new();
    for i in 0usize..n {
        if !vec_try_reserve(&mut nodes, 1) { return None; }
        vec_push(&mut nodes, Node { count: 0, first: 0, visited: false });
    }
    nodes[0].count += 1;
    if !vec_try_reserve(&mut links, 1) { return None; }
    vec_push(&mut links, nodes[0].first);
    nodes[1].first = 1;
    Some(Graph { nodes: nodes, links: links })
}
fn visit(g: &mut Graph, i: usize) -> Option<usize> {
    if i >= g.nodes.len() || g.nodes[i].count == 0 { return None; }
    g.nodes[i].count -= 1;
    Some(i)
}
fn first(nodes: &[Node]) -> usize {
    nodes[1].first
}
fn conflict(nodes: &[Node], g: &mut Graph) -> usize {
    nodes[1].first + g.links[0]
}
fn verify(n: usize) -> Option<usize> uses alloc {
    let mut g = create(n)?;
    let x = visit(&mut g, 0)?;
    g.nodes[x].visited = true;
    let head = first(&g.nodes);
    if !g.nodes[x].visited || g.nodes[x].count != 0 || g.links[0] != 0 { return None; }
    Some(head)
}
fn main() uses alloc {
    let ok = match verify(2) { Some(n) => n == 1, None => false, };
    assert ok;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/let head = first(\&g.nodes)/let head = conflict(\&g.nodes, \&mut g)/'
    reject 's/let head = first(\&g.nodes)/let head = first(\&mut g.nodes)/'
    reject 's/let mut nodes:/let nodes:/'
    reject 's/visit(g: \&mut Graph/visit(g: \&Graph/'
    reject 's/nodes\[0\].count += 1/nodes[0].count += true/'
    reject 's/nodes\[0\].count += 1/nodes[0].count = 1u32/'
    reject 's/nodes\[0\].count += 1/nodes[true].count += 1/'
    reject 's/nodes\[0\].count += 1/nodes[0].unknown += 1/'
    reject 's/nodes\[0\].count += 1/nodes[0].count.field = 1/'
    reject 's/nodes\[0\].count += 1/let moved = nodes[0]; nodes[0].count += 1/'
    reject 's/g.nodes\[x\].visited = true/g.nodes[x].visited = 1/'
    reject 's/g.nodes\[x\].visited = true/g.nodes[x].visited += false/'
    reject 's/nodes\[1\].first$/nodes[1].first = 1; nodes[1].first/'
    trap_bad 's/nodes\[0\].count += 1/nodes[2].count += 1/'
    trap_bad 's/nodes\[0\].count += 1/nodes[0].count = usize::MAX; nodes[0].count += 1/'
    trap_bad 's/g.nodes\[i\].count -= 1/g.nodes[i].count -= 2/'
    trap_bad 's/g.nodes\[x\].visited = true/g.nodes[2].visited = true/'
done
printf 'Scalar member updates, bounds, arithmetic and rejection checks passed.\n'
