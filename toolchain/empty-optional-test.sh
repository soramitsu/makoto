#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-optional.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional value contract failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod items;
fn main() {}
#file items
#[derive(Copy)]
struct Flags { required: bool, bound: [bool; 4] }

fn collect(keys: &[u8], count: usize) -> Option<Flags>
    requires count <= 4 && count <= keys.len()
{
    if count == 0 { return None; }
    Some(Flags { required: true, bound: [false; 4] })
}
fn allowed(x: u8) -> Option<bool> {
    if x == 0 { return None; }
    Some(x < 2)
}
fn small(x: u8) -> Option<u8> { Some(x) }
fn bytes(x: u8) -> [u8; 2] { [x; 2] }

example collect(b"x", 1) == Some(Flags { required: true, bound: [false; 4] });
example collect(b"", 0) admits Some(Flags { required: false, bound: [false; 4].update(0, true) });
example collect(b"abc", 3) == None;
example allowed(1) == Some(true);
example allowed(2) == None;
example small(5) == Some(4);
example bytes(7) == [6, 7];
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 7 ] || fail 'proposal count'
    "$work/test"
    trap_bad 's/b"x", 1/b"x", 2/'
    for change in 's/admits Some/forbids Some/' \
        's/== None/!= None/' \
        's/== None/== Some(1)/' \
        's/required: false/required: 1/' \
        's/required: false/unknown: false/' \
        's/required: false/required: count/' \
        's/4\].update(0/3].update(0/' \
        's/Some(true);/Some(2);/' \
        's/Some(4);/Some(256);/' \
        's/Some(4);/Some(x);/' \
        's/== \[6, 7\]/== [6, 7, 8]/' \
        's/== \[6, 7\]/== [6, 256]/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Optional values and fixed returns passed both modes, seven proposals, one trap and twelve refusals."
