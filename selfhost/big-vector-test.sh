#!/bin/sh
# A growing integer vector, two sorts of read-only inputs, a scoped
# exclusive view, a persistent proof snapshot, and a returned owner.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
mod vectors;
use vectors::append;
use vectors::copied;
use vectors::agrees;
fn exercise() -> Option<bool> uses alloc {
    let mut row: Vec<BigInt> = vec_new();
    if !append(&mut row,0) { return None; }
    if !append(&mut row,-340282366920938463463374607431768211461) { return None; }
    let expected: [BigInt;2] = [0,-340282366920938463463374607431768211461];
    if !agrees(&row,&expected) { return Some(false); }
    let mut other = copied(&row)?;
    if !append(&mut row,1) { return None; }
    if agrees(&row,&other) { return Some(false); }
    if !agrees(&other,&expected) { return Some(false); }
    other[1] = other[1]-1;
    if other[1] != -340282366920938463463374607431768211462 { return Some(false); }
    if row[1] != -340282366920938463463374607431768211461 { return Some(false); }
    Some(true)
}
fn main() -> u8 uses alloc {
    if exercise() != Some(true) { return 1; }
    0
}
#file vectors
lemma longer(xs: Seq<BigInt>, n: BigInt)
    ensures xs.push(n).len() == xs.len()+1
{}
fn place(a: &mut [BigInt], n: BigInt)
    ensures a.len() == old(a).len()
{
    if a.len() > 0 { a[a.len()-1] = n; }
}
pub fn append(a: &mut Vec<BigInt>, n: BigInt) -> bool {
    let ok = vec_try_reserve(&mut a,1);
    if !ok { return false; }
    proof { longer(a@,n); }
    vec_push(&mut a,n);
    place(&mut a,n);
    true
}
pub fn copied(a: &[BigInt]) -> Option<Vec<BigInt>> {
    let mut out: Vec<BigInt> = vec_new();
    let ok = vec_try_reserve(&mut out,a.len());
    if !ok { return None; }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len()
        invariant out.len() == i
        invariant capacity(out) >= a.len()
        decreases a.len()-i
    {
        let n = a[i];
        proof { longer(out@,n); }
        vec_push(&mut out,n);
        i += 1;
    }
    Some(out)
}
pub fn agrees(a: &[BigInt], b: &[BigInt]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() {
        if i >= b.len() || a[i] != b[i] { return false; }
    }
    true
}
#spec vectors
pub fn append(a: &mut Vec<BigInt>, n: BigInt) -> bool uses alloc
    ensures result ==> a.len() == old(a).len()+1
    ensures !result ==> a.len() == old(a).len();
pub fn copied(a: &[BigInt]) -> Option<Vec<BigInt>> uses alloc
    ensures match result { Some(row) => row.len() == a.len(), None => true, };
pub fn agrees(a: &[BigInt], b: &[BigInt]) -> bool
    ensures result ==> a.len() == b.len();
example append([] => [2],2) admits true;
example append([1] => [1],2) forbids true;
example copied([]) admits Some([]);
example copied([-340282366920938463463374607431768211461]) admits Some([-340282366920938463463374607431768211461]);
example copied([-1]) forbids Some([]);
example agrees([1],[]) != true;
MKT
compile() {
    "$tool" < "$1" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/main"
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/code.c" -o "$tmp/tests"
}
for tool do
    compile "$tmp/input"
    "$tmp/main"
    "$tmp/tests"
done
test "$(grep -c 'm_bool admitted=' "$tmp/code.c")" = 6
for change in 's/forbids true/admits true/' 's/forbids Some(\[\])/admits Some([])/' 's/\[1\],\[\]) != true/[1],[]) == true/'
do
    sed "$change" "$tmp/input" > "$tmp/changed"
    compile "$tmp/changed"
    if "$tmp/tests" >/dev/null 2>&1; then exit 1; fi
done
for change in 's/fn place(a: \&mut \[BigInt\]/fn place(a: \&[BigInt]/' 's/let mut other/let other/' 's/vec_push(\&mut a,n)/vec_push(\&mut a,true)/' 's/let mut row: Vec<BigInt>/let mut row: Vec<u64>/' 's/longer(a@,n)/longer(a@,true)/' 's/copied(\[-1\])/copied([true])/'
do
    sed "$change" "$tmp/input" > "$tmp/changed"
    if "$tool" < "$tmp/changed" > /dev/null 2>&1; then exit 1; fi
done
echo 'BigInt vectors passed a direct client, six proposals, three changed results and six invalid programs.'
