#!/bin/sh
# The immutable vector owns each record and its nested byte buffers.
# Two views of that storage can coexist for one call.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-table.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
struct Hit { offset: usize, captures: Vec<Vec<u8>> }
fn one() -> Option<Hit> uses alloc {
    let mut captures: Vec<Vec<u8>> = vec_new();
    let mut text: Vec<u8> = vec_new();
    let room_text = vec_try_reserve(&mut text,1);
    if !room_text { return None; }
    vec_push(&mut text,97u8);
    let room_captures = vec_try_reserve(&mut captures,2);
    if !room_captures { return None; }
    vec_push(&mut captures,text);
    let room_last = vec_try_reserve(&mut captures,1);
    if !room_last { return None; }
    vec_push(&mut captures,vec_new());
    let hit = Hit { offset:4, captures:captures };
    Some(hit)
}
fn collect() -> Option<Vec<Hit>> uses alloc {
    let mut found: Vec<Hit> = vec_new();
    let hit = one()?;
    let room_found = vec_try_reserve(&mut found,1);
    if !room_found { return None; }
    vec_push(&mut found,hit);
    Some(found)
}
fn compare(a: &[u8], b: &[u8]) -> bool uses io {
    print_str("c");
    a.len() == 1 && a[0] == 97 && b.len() == 0
}
fn select(i: usize, j: usize) -> Option<u8> uses io,alloc {
    let hits = collect()?;
    if i >= hits.len() || hits[i].captures.len() != 2 { return None; }
    if j >= hits[i].captures.len() { return None; }
    if !compare(&hits[i].captures[0],&hits[i].captures[1]) { return None; }
    if !compare(&hits[i].captures[0usize],&hits[i].captures[j]) { return None; }
    if hits[i].captures.len() != 2 { return None; }
    Some(7)
}
fn main() -> u8 uses io,alloc {
    if select(1,0) != None { return 1; }
    if select(0,2) != None { return 2; }
    if select(0,0) != None { return 3; }
    if select(0,1) != Some(7) { return 4; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/reason" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/reason" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
bounds() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected selected bounds trap for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = cccc
    grep -Eq ' = v_hits.data\[t[0-9_]+\].field_captures.len;' "$tmp/client.c"
    grep -Eq ' = view\(v_hits.data\[t[0-9_]+\].field_captures.data\[t[0-9_]+\]\);' "$tmp/client.c"
    reject 's/let hits = collect/let mut hits = collect/'
    reject 's/hits\[i\].captures.len()/hits[true].captures.len()/'
    reject 's/hits\[i\].captures.len()/hits[i+0].captures.len()/'
    reject 's/hits\[i\].captures.len()/hits[i].missing.len()/'
    reject 's/hits\[i\].captures.len()/hits[i].offset.len()/'
    reject 's/hits\[i\].captures.len()/hits[i].captures.len(1)/'
    reject 's/hits\[i\].captures.len()/hits[i].captures.capacity()/'
    reject 's/hits\[i\].captures.len()/hits[i].captures.len/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[i].offset[0]/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[i].missing[0]/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[true].captures[0]/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[i].captures[false]/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[i].captures[0..1]/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[i].captures[j+1]/'
    reject 's/\&hits\[i\].captures\[0\]/\&hits[i].captures[0][0]/'
    reject 's/\&hits\[i\].captures\[0\]/\&mut hits[i].captures[0]/'
    reject 's/\&hits\[i\].captures\[0\]/hits[i].captures[0]/'
    reject 's/\&hits\[i\].captures\[0\]/hits[i].captures/'
    reject 's/Some(7)$/let a = \&hits[i].captures[0]; Some(7)/'
    reject 's/Some(7)$/let a = hits[i].captures; Some(7)/'
    reject 's/Some(7)$/hits[i].captures[0] = vec_new(); Some(7)/'
    bounds 's/i >= hits.len() || //'
    bounds '/if j >= hits\[i\].captures.len()/d'
    bounds 's/\&hits\[i\].captures\[0\]/\&hits[1].captures[0]/'
done
echo 'Indexed byte rows passed four paths, paired views, 21 refusals and three bounds traps.'
