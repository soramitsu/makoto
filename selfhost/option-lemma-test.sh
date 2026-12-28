#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-option-lemma.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Option lemmas check failed (%s)\n' "$1" >&2; exit 1; }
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
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() { assert check::identity(4) == 4; }
#file check
pub fn identity(n: usize) -> usize {
    proof {
        inspect(Some(n), n);
        inspect(None, n);
        reverse(Some(n), n);
        reverse(None, n);
    }
    n
}
#spec check
pub fn identity(n: usize) -> usize ensures result == n;
#proof check
lemma inspect(r: Option<usize>, n: usize)
    requires match r { Some(k) => k == n, None => true, }
    ensures n >= 0
{
    match r {
        Some(k) => {
            if k == n { assert k == n; }
        },
        None => { assert n == n; },
    }
}
lemma reverse(r: Option<usize>, n: usize)
    requires match r { Some(k) => k == n, None => true, }
    ensures n >= 0
{
    match r {
        None => { assert n >= 0; },
        Some(value) => { assert value == n; }
    }
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/assert k == n/assert k != n/'
trap_bad 's/assert n == n/assert n != n/'
trap_bad 's/assert value == n/assert value != n/'
reject 's/None => { assert n == n;/None => { assert k == n;/'
reject 's/Some(k) => {/Some(n) => {/'
reject 's/Some(k) => {/Some(r) => {/'
reject 's/Some(k) => {/Some(k, n) => {/'
reject 's/Some(k) => {/Some(1) => {/'
reject 's/Some(k) => {/Ok(k) => {/'
reject 's/None => { assert n == n;/Some(z) => { assert n == n;/'
reject 's/None => { assert n == n;/None(x) => { assert n == n;/'
reject 's/None => { assert n == n; },//'
reject 's/None => { assert n == n; },/None => { }, None => { },/'
reject 's/Some(value) => { assert value == n; }/Some(value) => { assert n == n; }, Some(y) => { }/'
reject 's/    match r {/    match n {/'
reject 's/    match r {/    match other {/'
reject 's/    match r {/    match r + 1 {/'
reject 's/None => { assert n == n; }/None => assert n == n;/'
echo 'Scalar option lemmas passed both arm orders, three checked traps and 15 refusals.'
