#!/bin/sh
# Propagation after a shared byte argument has no earlier owner to drop.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-propagation.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/source" <<'MKT'
fn position(count: &mut [u8], kind: u8) -> Option<usize> {
    count[0] += 1;
    if kind == 0 { return None; }
    Some((kind-1) as usize)
}
fn peek(bytes: &[u8], pos: usize) -> Option<u8> {
    if pos >= bytes.len() { return None; }
    Some(bytes[pos])
}
fn flag(bytes: &[u8], pos: usize) -> Option<bool> {
    if pos >= bytes.len() { return None; }
    Some(bytes[pos] == 89)
}
fn inspect(bytes: &[u8], count: &mut [u8], kind: u8, check_flag: bool) -> Option<u8> uses alloc {
    let mut row: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut row,1) { return None; }
    vec_push(&mut row,5);
    let first = peek(&bytes,position(&mut count,kind)?)?;
    if check_flag && !flag(&bytes,position(&mut count,kind)?)? { return None; }
    Some(first)
}
fn main() -> u8 uses alloc {
    let mut count: [u8;1] = [0;1];
    if inspect(b"Ya",&mut count,0,true) != None || count[0] != 1 { return 1; }
    if inspect(b"Ya",&mut count,3,true) != None || count[0] != 2 { return 2; }
    if inspect(b"Ya",&mut count,1,false) != Some(89) || count[0] != 3 { return 3; }
    if inspect(b"Ya",&mut count,1,true) != Some(89) || count[0] != 5 { return 4; }
    if inspect(b"Ya",&mut count,2,true) != None || count[0] != 7 { return 5; }
    0
}
MKT
for tool do
    "$tool" < "$tmp/source" > "$tmp/client.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/check"
    "$tmp/check"
    for edit in 's/peek(\&bytes,/peek(\&count,/' 's/peek(\&bytes,/peek(\&mut bytes,/' \
        's/position(\&mut count,kind)?/position(\&mut count,kind)??/' \
        's/!flag(/!peek(/' 's/peek(\&bytes,position(\&mut count,kind)?)?/peek(\&bytes,position(\&mut count,kind)?)/' \
        's/peek(\&bytes,position(\&mut count,kind)?)/peek(\&bytes,flag(\&bytes,0)?)/'
    do
        sed "$edit" "$tmp/source" > "$tmp/bad"
        if cmp -s "$tmp/source" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Expected refusal for $edit" >&2
            exit 1
        fi
        grep -q 'unsupported or invalid' "$tmp/err"
    done
done
echo 'Checked nested failure, short-circuit evaluation, alias refusal and scalar types.'
