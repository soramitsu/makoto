#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-sequence.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Index sequence check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod append;
fn main() uses alloc {
    let ok = append::sample();
    assert ok;
}
#file append
fn add(keys: &mut Vec<usize>, x: usize) -> bool
    uses alloc
    ensures result ==> added(old(keys)@, x, keys@)
{
    let ok = vec_try_reserve(&mut keys, 1);
    if !ok { return false; }
    vec_push(&mut keys, x);
    true
}
pub fn sample() -> bool {
    let mut keys: Vec<usize> = vec_new();
    let first_ok = add(&mut keys, 5);
    if !first_ok { return false; }
    ghost let before = keys@;
    ghost let answer = value(keys@);
    ghost let wide = large(answer);
    proof {
        assert value(Seq::empty()) == 0;
        assert wide == large(5);
    }
    let second_ok = add(&mut keys, 9);
    if !second_ok { return false; }
    proof {
        assert wide > 0;
        assert answer == 5;
        assert value(before) == 5;
        assert added(before, 9, keys@);
        assert keys@.len() == 2;
        assert last(before, 9) == 9;
    }
    true
}
#spec append
pub const DIGITS: [u8; 2] = [5, 9];
pub spec fn first(s: Seq<u8>) -> int { s[0] as int }
pub spec fn value(k: Seq<usize>) -> int {
    if k.len() == 0 { 0 } else { k[0] as int }
}
pub spec fn large(x: int) -> int { x * 18446744073709551616 * 18446744073709551616 }
pub spec fn extend(k: Seq<usize>, x: int) -> Seq<usize> {
    if x >= 0 { if x <= 18446744073709551615 { k.push(x as usize) } else { k } } else { k }
}
pub spec fn added(k: Seq<usize>, x: usize, t: Seq<usize>) -> bool {
    first(DIGITS@) == 5 && extend(k, x as int) == t && k.push(x).len() == t.len()
}
pub spec fn last(k: Seq<usize>, x: usize) -> usize { k.push(x)[k.len()] }
pub fn sample() -> bool uses alloc;
MKT
trap_case() {
    mutate "$1"
    build "$tool" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "$1 status $code"
    grep -q 'Makoto runtime check failed' "$work/log"
}
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    trap_case 's/assert wide > 0/assert wide < 0/'
    trap_case 's/assert answer == 5/assert answer == 9/'
    trap_case 's/add(\&mut keys, 9)/add(\&mut keys, 4)/'
    trap_case 's/added(old(keys)@, x/added(keys@, x/'
    trap_case 's/k.push(x)\[k.len()\]/k.push(x)[k.len() + 1]/'
    trap_case 's/first(DIGITS@) == 5/first(DIGITS@) == 9/'
    # A fixed byte constant is itself a valid sequence argument.
    mutate 's/first(DIGITS@)/first(DIGITS)/'
    build "$tool" "$work/bad.mkt"
    "$work/test"
    trap_case 's/first(DIGITS@) == 5/first(DIGITS) == 9/'
done
reject 's/    uses alloc$/    uses alloc requires value(old(keys)@) == 0/'
reject 's/old(keys)@/old(x)@/'
reject 's/old(keys)@/old(keys)/'
reject 's/old(keys)@/old(keys, keys)@/'
reject 's/added(before, 9, keys@)/added(before, 9, old(keys)@)/'
reject 's/answer == 5/answer == true/'
reject 's/ghost let answer = value(keys@);/ghost let answer = added(before, 9, keys@);/'
reject 's/ghost let before = keys@;/ghost let before = keys;/'
reject 's/ghost let before = keys@;/ghost let before = 0;/'
reject 's/ghost let before = keys@;/ghost let before = keys@; let copied = before;/'
reject 's/ghost let answer = value(keys@);/ghost let answer = value(keys@); let copied = answer;/'
reject 's/first(DIGITS@)/first(k)/'
reject 's/first(DIGITS@)/first(DIGITS@@)/'
reject 's/first(DIGITS@)/first(MISSING)/'
reject 's/first(DIGITS@)/first(MISSING@)/'
reject 's/extend(k, x as int)/extend(DIGITS@, x as int)/'
reject 's/k.push(x as usize)/\&k/'
reject 's/k.push(x as usize)/k.push(x)/'
reject 's/k.push(x as usize)/k.push(false)/'
reject 's/k.push(x as usize)/k.push(1u8)/'
reject 's/k.push(x as usize)/k.push()/'
reject 's/k.push(x as usize)/k.push(x as usize, 1)/'
reject 's/k.push(x as usize)/Seq::empty(false)/'
reject 's/k.push(x as usize)/k.push(x as usize).size()/'
reject 's/-> Seq<usize>/-> \&[usize]/'
reject 's/extend(k, x as int) == t/extend(k, x as int) < t/'
reject 's/k.push(x)\[k.len()\]/k.push(x)[true]/'
printf 'Index sequences, vector entry and ghost snapshots, seven runtime traps and 27 refusals passed.\n'
