#!/bin/sh
# A failed inner call returns None before the cast. Plain casts preserve
# their range checks. Wrapping casts explicitly truncate the result.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-local-cast.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/source" <<'MKT'
fn read(count: &mut [u8], n: u64) -> Option<u64> {
    count[0] += 1;
    if n == 0 { return None; }
    Some(n)
}
fn get(count: &mut [u8], n: u64) -> Option<usize> uses alloc {
    let mut row: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut row,1) { return None; }
    vec_push(&mut row,8);
    let code = read(&mut count,n)? as usize;
    Some(code)
}
fn narrow(value: Option<u64>) -> Option<u8> {
    let small: u8 = value? as u8;
    Some(small)
}
fn low(value: Option<u64>) -> Option<u8> {
    let lo = value? as% u8;
    Some(lo)
}
fn pair(value: Option<u64>) -> Option<[usize; 2]> {
    let start = value? as usize;
    Some([start, start+1])
}
fn main() -> u8 uses alloc {
    let mut count: [u8;1] = [0;1];
    if get(&mut count,0) != None || count[0] != 1 { return 1; }
    if get(&mut count,257) != Some(257) || count[0] != 2 { return 2; }
    if narrow(None) != None || narrow(Some(255)) != Some(255) { return 3; }
    if low(Some(257)) != Some(1) { return 4; }
    let row = pair(Some(42));
    if row == None || pair(None) != None { return 5; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/check"
}
for tool do
    build "$tmp/source"
    "$tmp/check"
    sed 's/narrow(Some(255))/narrow(Some(256))/' "$tmp/source" > "$tmp/overflow"
    build "$tmp/overflow"
    rc=0
    "$tmp/check" 2> "$tmp/err" || rc=$?
    test "$rc" = 101
    for edit in 's/n)? as/n)?? as/' 's/n)? as/n) as/' 's/let code =/let code: u8 =/' \
        's/n)? as usize/n)? as usize + 1/' 's/n)? as usize/n? as usize/' \
        's/value? as u8/value? as bool/' 's/let small: u8/let small: u32/'
    do
        sed "$edit" "$tmp/source" > "$tmp/bad"
        if cmp -s "$tmp/source" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Expected refusal for $edit" >&2
            exit 1
        fi
        grep -q 'unsupported or invalid' "$tmp/err"
    done
done
echo 'Checked local propagation before numeric casts, a narrowing trap and seven refusal controls.'
