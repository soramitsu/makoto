#!/bin/sh
# A fresh scalar record can be consumed by the next fallible conversion.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-call.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
struct Cell { pos: usize, next: usize }
fn parse(data: &[u8], p: usize) -> Option<Cell> {
    if p >= data.len() || data[p] == 0 { return None; }
    Some(Cell { pos: p, next: p+1 })
}
fn take(data: &[u8], item: Cell) -> Option<Vec<u8>> uses alloc {
    if item.pos >= data.len() || data[item.pos] == 33 { return None; }
    let mut out: Vec<u8> = vec_new();
    let ready = vec_try_reserve(&mut out, 1);
    if !ready { return None; }
    vec_push(&mut out, data[item.pos]);
    Some(out)
}
fn collect(data: &[u8]) -> Option<usize> uses alloc {
    let mut pos: usize = 0;
    let mut count: usize = 0;
    while pos < data.len()
        decreases data.len()-pos
    {
        let cell = parse(&data, pos)?;
        let next = cell.next;
        if next <= pos || next > data.len() { return None; }
        let text = take(&data, cell)?;
        if text.len() != 1 { return None; }
        count += 1;
        pos = next;
    }
    Some(count)
}
fn main() -> u8 uses alloc {
    let first = collect(b"abc");
    match first { Some(n) => { if n != 3 { return 1; } } None => { return 2; } }
    let bad = collect(b"ab!");
    match bad { Some(_) => { return 3; } None => {} }
    let empty = collect(b"ab\x00");
    match empty { Some(_) => { return 4; } None => {} }
    0
}
MKT
for tool do
    "$tool" < "$tmp/input" > "$tmp/out.c"
    set -- -std=c11 -Werror=incompatible-pointer-types -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
    "$tmp/out"
    for edit in 's/pos = next;/pos = cell.next;/' \
        's/let next = cell.next;/let copy = cell; let next = cell.next;/' \
        's/let cell = parse(\&data, pos)?;/let cell = parse(\&data, pos);/' \
        's/let text = take(\&data, cell)?;/let text = take(\&data, cell)?; let again = take(\&data, cell)?;/' \
        's/let text = take(\&data, cell)?;/let text = take(\&data, \&cell)?;/' \
        's/let text = take(\&data, cell)?;/let text = take(\&data[0..cell.next], cell)?;/' \
        '/let mut pos/i\
    let cell = parse(\&data, 0)?;
        /let cell = parse(\&data, pos)?;/d'
    do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Invalid optional transfer accepted for $edit" >&2
            exit 1
        fi
    done
done
echo 'Checked both failed calls, repeated success and seven invalid transfers.'
