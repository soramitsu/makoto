#!/bin/sh
# An Ok arm owns its byte allocation. Forwarding the result invalidates
# the old owner. The checked postcondition may inspect the live vector.
set -eu
seed=$1
checked=$2
dir=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-return.XXXXXXXX")
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$dir/good" <<'MKT'
#[derive(Copy)]
struct Failure { code: u8, file: u8, errno: i64 }
fn bytes(ok: bool) -> Result<Vec<u8>, Failure> uses alloc
    ensures is_ok(result) ==> unwrap_spec(result).len() == 1
{
    if !ok { return Err(Failure { code: 9, file: 5, errno: 0 }); }
    let mut data: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut data, 1);
    if !room { return Err(Failure { code: 3, file: 0, errno: 0 }); }
    vec_push(&mut data, 42);
    Ok(data)
}
fn forward(ok: bool) -> Result<Vec<u8>, Failure> uses alloc {
    let got: Result<Vec<u8>, Failure> = bytes(ok);
    got
}
fn unpack(ok: bool) -> Result<Vec<u8>, Failure> uses alloc {
    let source: Result<Vec<u8>, Failure> = forward(ok);
    let mut bytes: Vec<u8> = match source {
        Ok(content) => content,
        Err(reason) => { return Err(reason); }
    };
    assert bytes.len() == 1;
    bytes[0] = 19;
    Ok(bytes)
}
fn main() uses alloc {
    let first: Result<Vec<u8>, Failure> = unpack(true);
    match first { Ok(v) => { assert v.len() == 1 && v[0] == 19; }, Err(_) => { assert false; } }
    let second: Result<Vec<u8>, Failure> = unpack(false);
    match second { Ok(_) => { assert false; }, Err(e) => { assert e.code == 9 && e.file == 5; } }
}
MKT
build() {
    "$compiler" < "$1" > "$dir/test.c"
    set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$dir/test.c" -o "$dir/test"
}
mutate() {
    sed "$1" "$dir/good" > "$dir/changed"
    ! cmp -s "$dir/good" "$dir/changed" || exit 1
}
refuse() {
    mutate "$1"
    status=0
    "$compiler" < "$dir/changed" > "$dir/invalid.c" 2> "$dir/error" || status=$?
    if [ "$status" -ne 1 ]; then
        printf 'Expected translation refusal for %s, got %s\n' "$1" "$status" >&2
        exit 1
    fi
}
for compiler in "$seed" "$checked"; do
    build "$dir/good"
    "$dir/test"
    refuse 's/Ok(data)/Ok(ok)/'
    refuse 's/Ok(data)/Ok(\&data)/'
    refuse 's/Ok(data)/Ok(data, data)/'
    refuse 's/Ok(data)/Ok(missing)/'
    refuse 's/let got:/let mut got:/'
    refuse 's/^    got$/    let copy: Result<Vec<u8>, Failure> = got; got/'
    refuse 's/^    got$/    missing/'
    refuse 's/unwrap_spec(result).len()/unwrap_spec(result).len(1)/'
    refuse 's/unwrap_spec(result).len()/err_spec(result).len()/'
    refuse 's/unwrap_spec(result).len()/unwrap_spec(result).length()/'
    refuse 's/Ok(content) => content,/Ok(content) => reason,/'
    refuse 's/Ok(content) => content,/Ok(_) => content,/'
    refuse 's/Ok(content) => content,/Ok(content) => \&content,/'
    refuse 's/return Err(reason);/assert false;/'
    refuse 's/let mut bytes: Vec/let again: Result<Vec<u8>, Failure> = source; let mut bytes: Vec/'
    refuse 's/bytes\[0\] = 19;/match source { Ok(_) => {}, Err(_) => {} } bytes[0] = 19;/'
    refuse 's/let mut bytes: Vec/let mut source: Vec/'
    refuse 's/Ok(bytes)/Ok(source)/'
done
for change in 's/unwrap_spec(result).len() == 1/unwrap_spec(result).len() == 2/' \
    's/is_ok(result) ==>/is_err(result) ==>/' ; do
    mutate "$change"
    build "$dir/changed"
    status=0
    "$dir/test" > "$dir/out" 2> "$dir/error" || status=$?
    [ "$status" -eq 101 ] || exit 1
done
# A projected Vec<u8> field is a sequence only in a specification.
cat > "$dir/good" <<'MKT'
mod msg;
fn main() uses alloc { msg::exercise(); }
#file msg
fn check_message(m: &Message) -> bool {
    m.data.len() == 1 && m.data[0] == 42
}
pub fn exercise() uses alloc {
    let mut data: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut data, 1);
    if !room { return; }
    vec_push(&mut data, 42);
    let message: Message = Message { data: data, tag: 3 };
    let ok = check_message(&message);
    assert ok;
}
#spec msg
struct Message { data: Vec<u8>, tag: u8 }
pub spec fn accepted(data: Seq<u8>) -> bool { data.len() == 1 && data[0] == 42 }
fn check_message(m: &Message) -> bool
    ensures result == accepted(m.data@);
pub fn exercise() uses alloc;
MKT
for compiler in "$seed" "$checked"; do
    build "$dir/good"
    "$dir/test"
done
# Only the checked mode translates this private specification.
compiler=$checked
refuse 's/m.data@/m.tag@/'
refuse 's/m.data@/m.data/'
refuse 's/m.data@/m.unknown@/'
refuse 's/m.data@/m.data@@/'
refuse 's/m.data@/m.data@, m.data@/'
mutate 's/result == accepted/result != accepted/'
build "$dir/changed"
status=0
"$dir/test" > "$dir/out" 2> "$dir/error" || status=$?
[ "$status" -eq 101 ] || exit 1
echo 'Byte-vector moves and field projections passed with 18 shared refusals, five checked refusals and three contract traps.'
