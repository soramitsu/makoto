#!/bin/sh
# A present empty vector differs from None. Returning one must also
# release all earlier allocations, including inside a conditional.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-option-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Empty optional vector failed (%s)\n' "$1" >&2; exit 1; }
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
fn bytes(n: usize) -> Option<Vec<u8>> uses alloc {
    let mut tmp: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut tmp, 1) { return None; }
    vec_push(&mut tmp, 97u8);
    if n == 0 { return Some(vec_new()); }
    if n > 1 { return None; }
    Some(tmp)
}
fn words() -> Option<Vec<usize>> uses alloc {
    Some(vec_new())
}
fn verify(n: usize) -> Option<usize> uses alloc {
    let text = bytes(n)?;
    let ids = words()?;
    let count = text.len() + ids.len();
    Some(count)
}
fn main() uses alloc {
    let empty = match verify(0) { Some(n) => n == 0, None => false, };
    let one = match verify(1) { Some(n) => n == 1, None => false, };
    let none = match verify(2) { Some(n) => false, None => true, };
    assert empty && one && none;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/Some(vec_new())/Some(vec_new(1))/'
    reject 's/Some(vec_new())/Some(vec_new(), tmp)/'
    reject 's/Some(vec_new())/Some(other::vec_new())/'
    reject 's/Some(vec_new())/Some(vec_new() + tmp)/'
    reject 's/Some(vec_new())/Some(\&vec_new())/'
    reject 's/Option<Vec<usize>>/Option<usize>/'
    reject 's/Option<Vec<usize>>/Option<u8>/'
done
printf 'Empty optional vector returns and malformed constructor checks passed.\n'
