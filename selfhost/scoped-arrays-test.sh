#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scoped-arrays.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scoped array check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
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
cat > "$work/main.mkt" <<'MKT'
fn read(flag: bool) -> Option<[u8; 3]> {
    if flag { return Some([9u8,8,7]); }
    None
}
fn choose(first: bool, flag: bool) -> u8 {
    let original = b"ab\x00";
    let mut copy = original;
    copy[2] = 5;
    let mut n = 0usize;
    {
        let mut i = copy.len();
        while i > 1
            decreases i
        {
            n += 1;
            i -= 1;
        }
        assert copy[2] == 5 && original[2] == 0;
    }
    {
        let i = 2usize;
        assert i == n;
    }
    let selected = if first { copy } else {
        match read(flag) {
            Some(a) => a,
            None => { return 0; }
        }
    };
    copy[2] = 3;
    selected[n]
}
fn main() {
    assert choose(true, false) == 5;
    assert choose(false, true) == 7;
    assert choose(false, false) == 0;
    let empty = b"";
    let mut owned = empty;
    assert owned.len() == 0;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/let mut copy = original;/let copy = original;/'
reject 's/copy\[2\] = 5;/original[2] = 5;/'
reject 's/let mut copy = original;/let mut copy: [u8;4] = original;/'
reject 's/let selected =/assert i == n; let selected =/'
reject 's/let selected =/i = n; let selected =/'
reject 's/let i = 2usize;/let i = 2usize; i = 4;/'
reject 's/let i = 2usize;/let i = 2usize; return true;/'
reject 's/Some(a) => a/Some(a) => [4u8;2]/'
reject 's/Some(a) => a/Some(a) => [4u32;3]/'
reject 's/None => { return 0; }/None => { let q = 0u8; }/'
reject 's/fn main()/fn bad(x: \&[u8]) { let mut y = x; y[0] = 1; } fn main()/'
reject 's/fn main()/fn bad() { let mut x = [1u8;4]; let mut y = \&x; y[0] = 1; } fn main()/'
printf 'Literal copies, nested array choices, block scope and 12 refusals passed.\n'
