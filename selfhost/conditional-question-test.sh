#!/bin/sh
# Execute just the selected scalar arm. A unit arm falls through to
# the next statement and cannot supply a value or an early return.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conditional-question.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
fn probe(count: &mut [u8], good: bool) -> Option<usize> {
    count[0] += 1;
    if !good { return None; }
    Some(9)
}
fn read(count: &mut [u8], previous: Option<u8>, skip: bool, good: bool) -> Option<u8> uses alloc {
    match previous {
        Some(v) => { return Some(v); },
        None => (),
    }
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch, 1) { return None; }
    vec_push(&mut scratch, 1);
    let n = if skip { 4usize } else { probe(&mut count, good)? };
    let p: usize = if skip { probe(&mut count, true)? } else { 4usize };
    if p + n != 13 { return Some(1); }
    Some(8)
}
fn main() -> u8 uses alloc {
    let mut count: [u8;1] = [0;1];
    if read(&mut count,Some(2),false,false) != Some(2) || count[0] != 0 { return 1; }
    if read(&mut count,None,true,false) != Some(8) || count[0] != 1 { return 2; }
    if read(&mut count,None,false,false) != None || count[0] != 2 { return 3; }
    if read(&mut count,None,false,true) != Some(8) || count[0] != 3 { return 4; }
    0
}
MKT
reject() {
    sed "$1" "$tmp/source" > "$tmp/mutation"
    if cmp -s "$tmp/source" "$tmp/mutation"; then exit 1; fi
    rc=0
    "$tool" < "$tmp/mutation" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected refusal for $1" >&2
        exit 1
    }
}
flags=
if test "${SANITIZE:-0}" = 1; then flags='-fsanitize=address,undefined -fno-sanitize-recover=all'; fi
for tool do
    "$tool" < "$tmp/source" > "$tmp/client.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types $flags "$tmp/client.c" -o "$tmp/client"
    "$tmp/client"
    reject 's/None => (),/None => () + 1,/'
    reject 's/None => (),/Some(z) => (),/'
    reject 's/let p: usize/let p: bool/'
    reject 's/count, good)?/count, good)??/'
    reject 's/count, true)?/count, true)/'
    reject 's/count, good)?/count, good)?; 4usize/'
    reject 's/probe(\&mut count, good)?/skip?/'
    reject 's/fn main()/fn bad(p: Option<u8>) -> u8 { match p { Some(v) => v, None => (), } } fn main()/'
    reject 's/fn main()/fn bad(p: Option<u8>) -> u8 { let v: u8 = match p { Some(i) => i, None => (), }; v } fn main()/'
done
echo 'Checked lazy scalar initializers, unit match fallthrough and nine refusal controls.'
