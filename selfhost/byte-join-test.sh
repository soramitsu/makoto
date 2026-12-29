#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-join.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Byte joins check failed (%s)\n' "$1" >&2; exit 1; }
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
mod parts;
fn main() uses alloc {
    let mut v: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut v, 6);
    if !ok { return; }
    vec_push(&mut v, 11);
    parts::write(&mut v, b"ab");
    assert v.len() == 6 && v[0] == 11 && v[5] == 42;
    parts::check(true);
    parts::check(false);
}
#file parts
enum Reject { Short, Busy }
pub fn write(v: &mut Vec<u8>, data: &[u8])
    uses alloc
    requires data.len() == 2
    ensures v@ == old(v)@.concat(header(data.len() as u64)@).concat(data@).concat(TAG@)
{
    vec_push(&mut v, 1);
    vec_push(&mut v, 2);
    vec_extend_from_slice(&mut v, &data);
    vec_push(&mut v, 42);
}
fn sample(ok: bool) -> Result<Vec<u8>, Reject>
    uses alloc
    ensures is_ok(result) ==> unwrap_spec(result)@ == Seq::empty().concat(header(2)@).concat([0u8; 0]@).concat(TAG@)
{
    if !ok { return Err(Reject::Busy); }
    let mut bytes: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut bytes, 3);
    if !room { return Err(Reject::Short); }
    vec_push(&mut bytes, 1);
    vec_push(&mut bytes, 2);
    vec_push(&mut bytes, 42);
    Ok(bytes)
}
pub fn check(ok: bool) uses alloc {
    let out: Result<Vec<u8>, Reject> = sample(ok);
    match out {
        Ok(bytes) => { assert bytes.len() == 3; },
        Err(e) => { assert e == Reject::Busy; }
    }
}
#spec parts
pub spec fn header(n: u64) -> [u8; 2] { [1u8, (n % 256) as u8] }
pub const TAG: [u8; 1] = [42u8];
MKT
for compiler in "$seed" "$checked"; do
    build "$compiler" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/vec_push(&mut v, 2)/vec_push(\&mut v, 3)/'
trap_bad 's/vec_push(&mut bytes, 2)/vec_push(\&mut bytes, 3)/'
trap_bad 's/concat(header(2)@)/concat(header(1)@)/'
trap_bad 's/concat(data@)/concat(TAG@)/'
trap_bad 's/concat(\[0u8; 0\]@)/concat([0u8; 1]@)/'
trap_bad 's/is_ok(result) ==>/is_err(result) ==>/'
reject 's/concat(header(2)@)/concat(header(false)@)/'
reject 's/concat(header(2)@)/concat(header(2))/'
reject 's/concat(TAG@)/concat(unknown@)/'
reject 's/concat(TAG@)/concat(TAG@, TAG@)/'
reject 's/concat(TAG@)/concat()/'
reject 's/concat(data@)/concat(ok@)/'
reject 's/concat(data@)/other(data@)/'
reject 's/old(v)@/old(data, v)@/'
reject 's/old(v)@/old(unknown)@/'
reject 's/unwrap_spec(result)@/err_spec(result)@/'
reject 's/unwrap_spec(result)@/unwrap_spec(ok)@/'
reject 's/empty()/empty(true)/'
reject 's/\[0u8; 0\]@/[0u64; 0]@/'
echo 'Byte sequence joins passed both modes, six traps and 13 refusals.'
