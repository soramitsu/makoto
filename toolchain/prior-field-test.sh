#!/bin/sh
# Element changes must be visible even when the two lengths are equal.
set -eu
test "$#" -eq 1
tool=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prior-field.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/source" <<'MKT'
struct Acc { ends: Vec<usize>, other: Vec<usize> }
fn set(v: &mut Vec<usize>) {
    if v.len() > 0 { v[0] = 11; }
}
fn observe(p: &mut Acc, write: bool)
    ensures write ==> p.ends@ != old(p).ends@
    ensures !write ==> p.ends@ == old(p).ends@
    ensures p.other@ == old(p).other@
{
    if write { set(&mut p.ends); }
}
fn main() -> u8 uses alloc {
    let mut p = Acc { ends: vec_new(), other: vec_new() };
    let room = vec_try_reserve(&mut p.ends,1);
    if !room { return 1; }
    vec_push(&mut p.ends,9);
    observe(&mut p,false);
    observe(&mut p,true);
    if p.ends.len() != 1 || p.ends[0] != 11 { return 2; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/check"
}
build "$tmp/source"
"$tmp/check"
for edit in 's/write ==> p.ends@ !=/write ==> p.ends@ ==/' 's/!write ==> p.ends@ ==/!write ==> p.ends@ !=/' 's/other@ ==/other@ !=/'
do
    sed "$edit" "$tmp/source" > "$tmp/changed"
    build "$tmp/changed"
    rc=0
    "$tmp/check" 2> "$tmp/error" || rc=$?
    test "$rc" = 101
done
for edit in 's/old(p).ends@/old(p).absent@/' 's/old(p).ends@/old(p).ends/' 's/old(p).ends@/old(q).ends@/' \
    's/old(p).ends@/old(p).ends@ + 1/' 's/other@ ==/other@ </' 's/old(p).other@/old(p,p).other@/'
do
    sed "$edit" "$tmp/source" > "$tmp/changed"
    if cmp -s "$tmp/source" "$tmp/changed" || "$tool" < "$tmp/changed" > "$tmp/bad.c" 2> "$tmp/error"; then
        echo "Expected refusal for $edit" >&2
        exit 1
    fi
    grep -q 'unsupported or invalid' "$tmp/error"
done
echo 'Compared word-vector entry snapshots, trapped three false postconditions and refused six malformed projections.'
