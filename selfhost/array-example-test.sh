#!/bin/sh
# A named table, a list and an updated sequence in one mutable example.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-table.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
fail() { echo "Array proposal failure ($1)" >&2; exit 1; }
cat > "$tmp/good" <<'MKT'
mod table;
fn main() {}
#file table
pub fn amend(words: &mut [u32; 2], bytes: &[u8; 3]) {
    words[1] = bytes[1] as u32;
}
#spec table
const START: [u32; 2] = [11, 12];
const OTHER: [u32; 1] = [3];
const WRONG: [u8; 2] = [11, 12];
pub fn amend(words: &mut [u32; 2], bytes: &[u8; 3])
    ensures words[0] == old(words)[0] && words[1] == bytes[1] as u32;
example amend(START => START.update(1, 42), [0u8; 3].update(1, 22).update(1, 42));
example amend(START => [11, 12], [12u8; 3]);
example amend([11, 12] => START, [1, 42, 3]) != ();
MKT
reject() {
    sed "$1" "$tmp/good" > "$tmp/bad"
    if "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then fail "$1"; fi
    count=$((count+1))
}
build() {
    "$tool" < "$1" > "$tmp/out.c"
    set -- -std=c11 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types "$tmp/out.c"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -o "$tmp/out"
}
for tool in "$1" "$2"; do
    build "$tmp/good"
    "$tmp/out"
    count=0
    reject 's/START =>/OTHER =>/'
    reject 's/START =>/WRONG =>/'
    reject 's/START =>/words =>/'
    reject 's/START =>/unknown =>/'
    reject 's/=> START.update/=> OTHER.update/'
    reject 's/=> START.update/=> WRONG.update/'
    reject 's/=> START.update/=> words.update/'
    reject 's/START.update(1/START.update(2/'
    reject 's/START.update(1/START.update(1u8/'
    reject 's/START.update(1/START.update(-1/'
    reject 's/START.update(1/START.update(words/'
    reject 's/START.update(1, 42)/START.update(1, 1u8)/'
    reject 's/update(1, 22)/update(1, 256)/'
    reject 's/update(1, 22)/update(3, 2)/'
    reject 's/update(1, 22)/update(1)/'
    reject 's/update(1, 22)/update(1, 22, 3)/'
    reject 's/START.update/START.push/'
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 3 ] || fail examples
for edit in 's/START.update(1, 42)/START.update(1, 41)/' 's/11, 12],/12, 12],/' 's/!= ();/;/' ; do
    sed "$edit" "$tmp/good" > "$tmp/false"
    build "$tmp/false"
    if "$tmp/out" > "$tmp/log" 2>&1; then fail "$edit"; fi
done
echo "Array examples passed three proposals, three changed states and $count refusals."
