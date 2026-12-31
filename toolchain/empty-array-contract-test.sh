#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-array-contract.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional array contract failed (%s)\n' "$1" >&2; exit 1; }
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
mod words;
fn main() {}
#file words
#[derive(Copy)]
struct Count { n: u64 }

fn encode(q: Count) -> Option<[u8; 3]>
    requires q.n > 0
{
    if q.n == 1 { return Some([3u8, 4, 5]); }
    return None;
}
fn pair(x: u32) -> Option<[u32; 2]> { Some([x, x]) }

example encode(whole(1)) == Some(b"\x03\x04\x05");
example encode(whole(8)) == None;
example encode(whole(7)) admits Some([0, 1, 2]);
example pair(4) == Some([4u32, 4]);
#spec words
spec fn whole(n: u64) -> Count { Count { n: n } }
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 4 ] || fail 'proposal count'
    "$work/test"
    trap_bad 's/whole(1)/whole(0)/'
    for change in 's/admits Some/forbids Some/' \
        's/== None/!= None/' \
        's/== None/== Some(1)/' \
        's/== None/== None(1)/' \
        's/whole(1)/whole(false)/' \
        's/whole(8)/whole(q)/' \
        's/0, 1, 2/0, 1, 2, 3/' \
        's/0, 1, 2/0, 256, 2/' \
        's/4u32, 4/4u32, 4, 4/' \
        's/4u32, 4/4u8, 4/' \
        's/== None;/== None true;/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Empty array contracts passed both modes, four proposals, one trap and eleven refusals."
