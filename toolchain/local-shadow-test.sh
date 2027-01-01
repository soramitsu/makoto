#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-local-shadow.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Local shadow check failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)]
struct Span { start: usize, end: usize }
#[derive(Copy)]
struct Reader { at: usize, end: usize, ok: bool }
fn read(s: Span) -> Reader {
    Reader { at: s.start, end: s.end, ok: s.start <= s.end }
}
fn take(r: &mut Reader) -> usize {
    r.at += 1;
    r.at
}
fn main() {
    let n: usize = 9;
    let length = [n as u8, 0, 0, 0];
    assert length.len() == 4;
    let length = [length[0] + 1u8];
    assert length.len() == 1 && length[0] == 10;
    let p = Span { start: 4, end: 6 };
    let mut p = read(p);
    let at = take(&mut p);
    assert at == 5 && p.at == 5 && p.end == 6 && p.ok;
    let mut p = read(Span { start: p.at, end: p.end });
    let next = take(&mut p);
    assert next == 6 && p.at == 6;
    let words = [1u32, 2, 3];
    let mut words = [words[2], words[0]];
    words[0] += 1;
    assert words[0] == 4 && words[1] == 1;
    let level = 5u8;
    if true {
        let mut level = level + 1;
        level += 1;
        assert level == 7;
    }
    assert level == 5;
    let mut offset: usize = 4;
    if offset == 4 {
        let offset = offset + 9;
        assert offset == 13;
    }
    offset += 1;
    assert offset == 5;
    let mut w: usize = 0;
    while w < 3 decreases 3 - w {
        let offset = 4 * w;
        assert offset == w * 4;
        w += 1;
    }
    assert offset == 5;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/let p = Span/let mut p = Span/'
reject 's/offset + 9/false/'
reject 's/assert offset == 13;/offset += 1;/'
reject 's/let offset = 4 \* w/let offset: u8 = 4u8/'
reject 's/offset += 1;/let offset = offset + 1;/'
reject 's/let mut p = read(p)/let p = read(p)/'
reject 's/let length = \[n/let mut length = [n/'
reject 's/let mut words/let words/'
reject 's/let words = \[1u32/let mut words = [1u32/'
reject 's/let mut words =/let mut words: [u8; 2] =/'
reject 's/let mut level =/level += 1; let mut level =/'
reject 's/let mut level =/let mut level: bool =/'
reject 's/let level = 5u8/let level = 5u8; let mut level = 7u8/'
reject 's/let n: usize = 9;/let n: usize = 9; let n = \&n;/'
reject 's/fn main() {/fn main() uses alloc { let n: Vec<u8> = vec_new();/'
reject 's/fn main() {/fn main() uses alloc { let q = 2u8; let q: Vec<u8> = vec_new();/'
reject 's/fn read(s: Span) -> Reader {/fn read(s: Span) -> Reader { let mut s = s;/'
printf 'Local shadowing checks passed for values, arrays, records and owned storage.\n'
