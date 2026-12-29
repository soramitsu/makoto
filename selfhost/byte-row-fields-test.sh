#!/bin/sh
# A row retains its byte field while a scalar field is updated.
# An Option may transfer a scalar owner into a final record exactly once.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-fields.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/rows" <<'MKT'
struct Entry { key: Vec<u8>, count: u64 }
fn is_key(bytes: &[u8], value: u8) -> bool {
    bytes.len() == 1 && bytes[0] == value
}
fn read(rows: &[Entry], i: usize, value: u8) -> u64 {
    if is_key(&rows[i].key, value) { return rows[i].count; }
    0
}
fn append(entries: &mut Vec<Entry>, value: u8, amount: u64) -> bool uses alloc {
    let mut key: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut key,1) { return false; }
    vec_push(&mut key,value);
    if !vec_try_reserve(&mut entries,1) { return false; }
    vec_push(&mut entries,Entry { key:key,count:amount });
    true
}
fn bump(entries: &mut Vec<Entry>, i: usize) -> bool {
    let prior = entries[i].count;
    entries[i].count = prior + 1;
    true
}
fn main() -> u8 uses alloc {
    let mut rows: Vec<Entry> = vec_new();
    if !append(&mut rows,255,11) { return 1; }
    if !append(&mut rows,1,2) { return 2; }
    if !bump(&mut rows,0) { return 3; }
    if read(&rows,0,255) != 12 { return 4; }
    if read(&rows,0,1) != 0 { return 5; }
    if read(&rows,1,1) != 2 { return 6; }
    0
}
MKT
cat > "$tmp/report" <<'MKT'
struct Span { start: usize, end: usize }
struct Packet { head: Span, rest: Vec<Span> }
fn build(n: usize) -> Option<Packet> uses alloc {
    let mut rows: Vec<Span> = vec_new();
    if !vec_try_reserve(&mut rows, 1) { return None; }
    vec_push(&mut rows,Span { start:3, end:4 });
    let span = Span { start:1, end:n };
    Some(Packet { head:span, rest:rows })
}
fn end(packet: &Packet) -> usize {
    if packet.rest.len() != 1 || packet.rest[0].start != 3 { return 0; }
    packet.head.end
}
fn check(n: usize) -> Option<usize> uses alloc {
    let packet = build(n)?;
    Some(end(&packet))
}
fn main() -> u8 uses alloc {
    if check(5) != Some(5usize) { return 1; }
    0
}
MKT
mutate() {
    sed "$3" "$tmp/$1" > "$tmp/$2"
    if cmp -s "$tmp/$1" "$tmp/$2"; then
        echo "missing mutation $2" >&2
        exit 1
    fi
}
mutate rows bounds 's/read(\&rows,0,255)/read(\&rows,2,255)/'
mutate rows bad_index 's/is_key(\&rows\[i\]/is_key(\&rows[true]/'
mutate rows wrong_field 's/is_key(\&rows\[i\].key/is_key(\&rows[i].count/'
mutate rows bad_write 's/entries\[i\].count = prior + 1;/entries[i].count = true;/'
mutate rows alias 's/count:amount });/count:amount }); if key.len() != 1 { return false; }/'
mutate rows shared 's/fn bump(entries: \&mut Vec<Entry>/fn bump(entries: \&[Entry]/;s/bump(\&mut rows/bump(\&rows/'
mutate report duplicate 's/head: Span,/head: Span, twin: Span,/;s/head:span,/head:span, twin:span,/'
mutate report reused 's/rest: Vec<Span>/rest: Vec<Span>, n: usize/;s/rest:rows }/rest:rows, n:span.start }/'
for tool do
    for name in rows report bounds; do
        "$tool" < "$tmp/$name" > "$tmp/code.c"
        set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
        if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
        "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/main"
        if test "$name" = bounds; then
            rc=0
            "$tmp/main" > "$tmp/log" 2>&1 || rc=$?
            test "$rc" = 101
            grep -qx 'Makoto runtime check failed' "$tmp/log"
        else
            "$tmp/main"
        fi
    done
    for name in bad_index wrong_field bad_write alias shared duplicate reused; do
        rc=0
        "$tool" < "$tmp/$name" > /dev/null 2> "$tmp/error" || rc=$?
        if test "$rc" != 1 || ! grep -q 'unsupported or invalid' "$tmp/error"; then
            echo "expected source rejection for $name" >&2
            exit 1
        fi
    done
done
echo 'Byte row fields and optional record moves passed two direct programs, one bounds failure and seven source rejections.'
