#!/bin/sh
# The inline byte field belongs to the one successful temporary.
# A failed operation never evaluates the arm that borrows the field.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inline-match.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
struct Info { length: u64, data: [u8;4] }
fn info(valid: bool) -> Result<Info,i64> uses alloc,io {
    print_str("i");
    if !valid { return Err(-5); }
    let mut data = [0u8;4];
    data[1] = 39;
    Ok(Info { length:4, data:data })
}
fn append(out: &mut Vec<u8>, key: &[u8], field: &[u8], keep: bool) -> Option<()> uses io,alloc {
    print_str("a");
    if !keep || field.len() != 4 || key.len() == 0 { return None; }
    if !vec_try_reserve(&mut out,2) { return None; }
    vec_push(&mut out,key[0]);
    vec_push(&mut out,field[1]);
    Some(())
}
fn write(out: &mut Vec<u8>, key: &[u8], valid: bool) -> Option<()> uses io,alloc {
    match info(valid) {
        Ok(snapshot) => append(&mut out,&key,&snapshot.data,true),
        Err(_) => None,
    }
}
fn read(key: &[u8], valid: bool) -> Option<u8> uses io,alloc {
    let mut out: Vec<u8> = vec_new();
    write(&mut out,&key,valid)?;
    if out.len() != 2 || out[0] != key[0] { return None; }
    Some(out[1])
}
fn selected(valid: bool) -> bool uses io,alloc {
    match info(valid) {
        Ok(s) => s.length == 4 && s.data[1] == 39,
        Err(e) => e != -5,
    }
}
fn main() -> u8 uses io,alloc {
    if read(b"A",false) != None { return 1; }
    if read(b"B",true) != Some(39) { return 2; }
    if read(b"",true) != None { return 3; }
    if !selected(true) || selected(false) { return 4; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/bad" "$tmp/source"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/reject.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/error" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run" > "$tmp/out"
    test "$(cat "$tmp/out")" = iiaiaii
    reject 's/info(valid) {/info(1) {/'
    reject 's/\&snapshot.data/\&mut snapshot.data/'
    reject 's/\&snapshot.data/snapshot.data/'
    reject 's/\&snapshot.data/\&snapshot.length/'
    reject 's/\&snapshot.data/\&snapshot.missing/'
    reject 's/Ok(snapshot)/Ok(_)/'
    reject 's/Ok(snapshot)/Ok(snapshot,other)/'
    reject 's/Ok(snapshot)/Err(snapshot)/'
    reject 's/Err(_) => None,/Ok(_) => None,/'
    reject 's/Err(_) => None,//'
    reject 's/Ok(s) => s.length == 4 \&\& s.data\[1\] == 39,/Ok(s) => { s.data[1] = 1; true },/'
    reject 's/Ok(s) => s.length == 4 \&\& s.data\[1\] == 39,/Ok(s) => { let borrowed = \&s.data; true },/'
    reject 's/Ok(s) => s.length == 4 \&\& s.data\[1\] == 39,/Ok(s) => { let taken = s; true },/'
    reject 's/Err(e) => e != -5/Err(e) => s.length == 4/'
    sed 's/field\[1\]/field[4]/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo 'Expected bounds trap for selected field' >&2; exit 1;
    }
done
echo 'Inline Result borrow passed single evaluation, both arms, 14 refusals and a bounds trap.'

