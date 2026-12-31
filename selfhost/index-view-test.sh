#!/bin/sh
# Model snapshots retain their own elements across growth and reallocation.
set -eu
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-view.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod sample;
fn main() uses alloc { let done = sample::exercise(); assert done; }
#file sample
fn push_slot(v: &mut Vec<usize>, n: usize) -> bool
    uses alloc
    ensures result ==> grew(old(v)@, v@, n)
    ensures result ==> v.len() == old(v).len() + 1
{
    ghost let prior = v@;
    let ok = vec_try_reserve(&mut v, 1);
    if !ok { return false; }
    vec_push(&mut v, n);
    proof {
        assert v@ == prior.push(n);
        assert prior.push(n).len() == prior.len() + 1;
        assert v@.len() == prior.len() + 1;
        assert v@ != prior;
    }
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
build() {
    "$tool" < "$1" > "$work/output.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/output.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/change"
    if cmp -s "$work/input" "$work/change"; then exit 1; fi
}
reject() {
    edit "$1"
    rc=0
    "$tool" < "$work/change" > "$work/output.c" 2> "$work/log" || rc=$?
    if [ "$rc" != 1 ]; then echo "Expected refusal for $1" >&2; exit 1; fi
}
fails() {
    edit "$1"
    build "$work/change"
    rc=0
    "$work/app" > "$work/log" 2>&1 || rc=$?
    if [ "$rc" -ne 101 ]; then echo "Expected trap for $1, got $rc" >&2; exit 1; fi
    if grep -Eq 'AddressSanitizer|runtime error:' "$work/log"; then cat "$work/log" >&2; exit 1; fi
}
test "$#" -gt 0
for tool do
    build "$work/input"
    "$work/app"
    edit 's/v@ == prior.push(n)/prior.push(n) == v@/'
    build "$work/change"
    "$work/app"
    reject 's/v@ == prior.push(n)/v@ < prior.push(n)/'
    reject 's/v@ == prior.push(n)/v@ == prior.push(true)/'
    reject 's/v@ == prior.push(n)/v@ == prior.push(3u64)/'
    reject 's/v@ == prior.push(n)/v@ == prior.push(n, n)/'
    reject 's/v@ == prior.push(n)/v@ == 1/'
    reject 's/v@ == prior.push(n)/v@ == b"index"/'
    reject 's/v@ == prior.push(n)/old(v)@ == prior.push(n)/'
    reject 's/prior.len()/prior.len(0)/'
    reject 's/ghost let prior/let prior/'
    reject 's/    true$/    prior.len() == 0/'
    fails 's/v@ == prior.push(n)/v@ != prior.push(n)/'
    fails 's/v@ == prior.push(n)/v@ == prior.push(42)/'
    fails 's/v@ != prior/v@ == prior/'
    fails 's/v@.len() == prior.len() + 1/v@.len() == prior.len() + 2/'
done
echo 'Index views passed both comparison orders, ten refusals and four traps per compiler.'
