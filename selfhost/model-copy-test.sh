#!/bin/sh
# Check each closed model result in its own storage.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-copy.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
fail() { echo "Array proposal failure ($1)" >&2; exit 1; }
cat > "$tmp/good" <<'MKT'
mod table;
fn main() {}
#file table
pub fn distinct(a: &[u8], b: &[u8]) -> bool { a[1] != b[1] }
pub fn write(a: &mut [u32; 2]) { a[0] = 3; }
pub fn start() -> [u8; 3] { [1u8; 3] }
#spec table
spec fn bytes() -> [u8; 3] { [1u8; 3] }
spec fn changed() -> [u8; 3] { bytes().update(1, 9) }
spec fn words() -> [u32; 2] { [7u32; 2] }
spec fn short() -> [u32; 1] { [7u32; 1] }
spec fn input(k: u8) -> [u8; 3] { [k, k, k] }
pub fn distinct(a: &[u8], b: &[u8]) -> bool
    requires a.len() == 3 && b.len() == 3
    ensures result <==> a[1] != b[1];
pub fn write(a: &mut [u32; 2]) ensures a == old(a).update(0, 3u32);
pub fn start() -> [u8; 3] ensures result == bytes();
example distinct(bytes(), changed()) == true;
example distinct(input(255), input(1)) == true;
example distinct(input(1u8), bytes()) == false;
example distinct(bytes().update(1, 9), bytes()) == true;
example distinct(changed(), changed()) == false;
example write(words() => words().update(0, 3));
example start() == bytes();
example start() != changed();
MKT
reject() {
    sed "$1" "$tmp/good" > "$tmp/bad"
    if cmp -s "$tmp/good" "$tmp/bad"; then fail "missing edit $1"; fi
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
    if [ "$tool" = "$1" ]; then continue; fi
    count=0
    reject 's/distinct(bytes(),/distinct(missing(),/'
    reject 's/distinct(bytes(),/distinct(a(),/'
    reject 's/distinct(bytes(),/distinct(start(),/'
    reject 's/distinct(bytes(),/distinct(words(),/'
    reject 's/distinct(bytes(),/distinct(input(),/'
    reject 's/distinct(bytes(),/distinct(input(a),/'
    reject 's/distinct(bytes(),/distinct(input(256),/'
    reject 's/distinct(bytes(),/distinct(input(2u16),/'
    reject 's/distinct(bytes(),/distinct(input(2 + 3),/'
    reject 's/distinct(bytes(),/distinct(input(2,),/'
    reject 's/distinct(bytes(),/distinct(input(1,2),/'
    reject 's/distinct(bytes(),/distinct(bytes(1),/'
    reject 's/distinct(bytes(),/distinct(bytes,/'
    reject 's/write(words()/write(short()/'
    reject 's/=> words()/=> short()/'
    reject 's/=> words()/=> bytes()/'
    reject 's/example start() == bytes()/example start() == words()/'
    reject 's/words().update(0/words().update(2/'
    reject 's/words().update(0/words().update(a/'
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 8 ] || fail examples
for edit in 's/changed()) == true/changed()) == false/' 's/words().update(0, 3)/words().update(0, 4)/' \
    's/example start() == bytes()/example start() != bytes()/' 's/example start() != changed()/example start() == changed()/'
do
    sed "$edit" "$tmp/good" > "$tmp/false"
    if cmp -s "$tmp/good" "$tmp/false"; then fail "missing edit $edit"; fi
    build "$tmp/false"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" -eq 101 ] || fail "$edit"
done
echo "Closed model results passed eight proposals, four traps and $count refusals."

