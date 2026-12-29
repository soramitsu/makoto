#!/bin/sh
# Keep entry values stable and hint locals in their own proof blocks.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-values.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/0" <<'MKT'
mod sample;
fn main() { let done = sample::exercise(); assert done; }
#file sample
pub fn exercise() -> bool { proof { count(5); } true }
#spec sample
pub fn exercise() -> bool ensures result;
example exercise() == true;
example exercise() != false;
#proof sample
lemma count(n: int) requires n >= 0 ensures n >= 0 {
    assert forall |i in 0..n| i < n by {
        if i < n {
            let e = i + n - 1;
            assert e >= i;
            let a: int = e - i;
            assert a == n - 1;
        }
    };
    assert n >= 0;
}
MKT
cat > "$tmp/1" <<'MKT'
mod sample;
fn main() { let done = sample::exercise(); assert done; }
#file sample
fn apply(s: &[i64]) requires s.len() == 3 && s[1] == 5 {
    proof { put(s, 1, -7); }
}
pub fn exercise() -> bool {
    let data: [i64;3] = [4, 5, 6];
    apply(&data);
    true
}
#spec sample
pub fn exercise() -> bool ensures result;
example exercise() == true;
example exercise() != false;
#proof sample
lemma put(s: Seq<i64>, i: int, z: i64)
    requires s.len() == 3 && s[1] == 5
    requires 0 <= i && i < s.len()
    ensures s.update(i, z)[i] == z
{
    assert s.update(i, z)[i] as int == z as int;
    assert s.update(i, z).len() == s.len();
    assert forall |j in 0..i| s.update(i, z)[j] == s[j];
    assert s[1] == 5;
}
MKT
cat > "$tmp/2" <<'MKT'
mod sample;
fn main() uses alloc { let done = sample::exercise(); assert done; }
#file sample
fn push_slot(v: &mut Vec<usize>, n: usize) -> bool
    uses alloc
    ensures result ==> grew(old(v)@, v@, n)
    ensures result ==> v.len() == old(v).len() + 1
{
    let ok = vec_try_reserve(&mut v, 1);
    if !ok { return false; }
    vec_push(&mut v, n);
    true
}
pub fn exercise() -> bool {
    let mut v: Vec<usize> = vec_new();
    let a = push_slot(&mut v, 7);
    let b = push_slot(&mut v, 8);
    if a && b { return v.len() == 2; }
    true
}
#spec sample
spec fn grew(before: Seq<usize>, after: Seq<usize>, n: usize) -> bool {
    after == before.push(n)
}
pub fn exercise() -> bool uses alloc ensures result;
example exercise() == true;
example exercise() != false;
MKT
sed 's/put(s, 1/put(s@, 1/' "$tmp/1" > "$tmp/3"
build() {
    "$compiler" < "$1" > "$tmp/test.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/test.c" -o "$tmp/test"
}
edit() {
    sed "$2" "$tmp/$1" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$1"; then exit 1; fi
}
check_trap() {
    edit "$@"
    build "$tmp/mutant"
    rc=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 101 ]; then echo "No trap for $2" >&2; exit 1; fi
    grep -q 'Makoto runtime check failed' "$tmp/err"
}
reject() {
    edit "$@"
    rc=0
    "$compiler" < "$tmp/mutant" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Expected refusal for $2" >&2; exit 1; fi
    grep -q 'unsupported or invalid' "$tmp/err"
}
for compiler do
    for src in 0 1 2 3; do
        build "$tmp/$src"
        "$tmp/test"
    done
    check_trap 0 's/e >= i/e < i/'
    check_trap 1 's/s.update(i, z)\[i\] as int/s.update(i, z)[3] as int/'
    check_trap 1 's/s.update(i, z).len()/s.update(3, z).len()/'
    check_trap 1 's/s.update(i, z).len()/s.update(-1, z).len()/'
    check_trap 2 's/grew(old(v)@/grew(v@/'
    reject 0 's/let e =/let i =/'
    reject 0 's/let e =/let n =/'
    reject 0 's/let a: int/let e: int/'
    reject 0 's/let e =/let mut e =/'
    reject 0 's/let e = i/let e = e/'
    reject 0 's/assert n >= 0;/assert e >= 0;/'
    reject 1 's/s.update(i, z).len()/s.update(i, true).len()/'
    reject 1 's/s.update(i, z).len()/s.update(false, z).len()/'
    reject 1 's/s.update(i, z).len()/s.update(i).len()/'
    reject 1 's/s.update(i, z).len()/s.update(i, z)[1].field/'
    reject 1 's/put(s, 1/put(s@@, 1/'
    reject 2 's/grew(old(v)@/grew(old(v)/'
    reject 2 's/grew(old(v)@/grew(old(v)@@/'
    reject 2 's/grew(old(v)@/grew(old(n)@/'
done
echo 'Proof values passed four programs, five traps and fourteen refusals per compiler.'
