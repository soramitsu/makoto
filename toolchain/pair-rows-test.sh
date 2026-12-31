#!/bin/sh
# Retain row ownership across indexed loans, snapshots, moves and erasure.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
struct Table { buckets: [Vec<(Key, Vec<u8>)>; 4] }
struct Key { code: usize, data: Vec<u8> }
type Entry = (Key, Vec<u8>);
struct Index { buckets: [Vec<Entry>; 2], used: usize }
fn table() -> Table {
    let m: Table = Table { buckets: [vec_new(), vec_new(), vec_new(), vec_new()] };
    m
}
fn make_key(n: usize) -> Key uses alloc {
    let mut data: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut data, 1);
    vec_push(&mut data, 89);
    Key { code: n, data: data }
}
fn build(n: usize) -> Entry uses alloc {
    let mut content: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut content, 1);
    vec_push(&mut content, 17);
    let key = make_key(n);
    (key, content)
}
fn matches(key: &Key, code: usize) -> bool {
    key.code == code && key.data.len() == 1 && key.data[0] == 89
}
fn lookup(entries: &Vec<Entry>, code: usize) -> Option<usize> {
    for i in 0..entries.len() {
        if matches(&entries[i].0, code) { return Some(i); }
    }
    None
}
fn payload(bytes: &[u8]) -> u8 { bytes[0] }
fn insert(t: &mut Table, i: usize, n: usize) uses alloc
    requires i < 4
    ensures t.buckets[i].len() == old(t).buckets[i].len() + 1
{
    assert vec_try_reserve(&mut t.buckets[i], 1);
    vec_push(&mut t.buckets[i], build(n));
}
fn clone_payload(t: &Table, b: usize, i: usize) -> Vec<u8> uses alloc {
    let mut copy: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut copy, t.buckets[b][i].1.len());
    assert room;
    vec_extend_from_slice(&mut copy, &t.buckets[b][i].1);
    copy
}
fn find(t: &Table, i: usize, n: usize) -> Option<usize> {
    lookup(&t.buckets[i], n)
}
fn erase(t: &mut Table, i: usize, k: usize) -> Entry
    requires i < 4
    requires k < t.buckets[i].len()
    ensures t.buckets[i].len() + 1 == old(t).buckets[i].len()
{
    let e = vec_remove(&mut t.buckets[i], k);
    e
}
fn main() uses alloc {
    let mut a = table();
    let mut b = table();
    assert a == b;
    for i in 0..12 {
        insert(&mut a, i % 4, i);
        assert a != b;
        insert(&mut b, i % 4, i);
        assert a == b;
    }
    assert find(&a, 2, 6) == Some(1);
    assert find(&a, 0, 6) == None;
    assert a.buckets[2].len() == 3;
    assert a.buckets[2][1].0.code == 6;
    assert matches(&a.buckets[2][1].0, 6);
    let copy = clone_payload(&a, 2, 1);
    assert copy.len() == 1;
    assert copy[0] == 17;
    assert payload(&a.buckets[2][1].1) == 17;
    let removed = erase(&mut a, 2, 1);
    assert removed.0.code == 6;
    assert a != b;
    assert find(&a, 2, 10) == Some(1);
    let mut x = Index { buckets: [vec_new(), vec_new()], used: 1 };
    assert vec_try_reserve(&mut x.buckets[1], 1);
    vec_push(&mut x.buckets[1], removed);
    assert lookup(&x.buckets[1], 6) == Some(0);
    assert x.buckets[0].len() == 0;
}
EOF
refuse() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then exit 1; fi
    code=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" != 1 ]; then
        echo "unexpected compiler status $code for $1" >&2
        exit 1
    fi
}
traps() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    "$compiler" < "$tmp/bad" > "$tmp/bad.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/bad.c" -o "$tmp/bad-run"
    code=0
    "$tmp/bad-run" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" != 101 ]; then
        echo "missing trap for $1" >&2
        exit 1
    fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse 's/vec_new(), vec_new(), vec_new(), vec_new()/vec_new(), vec_new(), vec_new()/'
    refuse 's/vec_new(), vec_new(), vec_new(), vec_new()/vec_new(), vec_new(), vec_new(), vec_new(), vec_new()/'
    refuse 's/; 4\]/; 0]/'
    refuse 's/; 2\]/; true]/'
    refuse 's/vec_new(), vec_new()\], used/vec_new(), 1], used/'
    refuse 's/struct Table/#[derive(Copy)] struct Table/'
    refuse 's/let mut a = table()/let a = table()/'
    refuse 's/t: \&mut Table/t: \&Table/g'
    refuse 's/vec_push(\&mut t.buckets\[i\]/vec_push(\&t.buckets[i]/'
    refuse 's/lookup(\&t.buckets\[i\]/lookup(\&mut t.buckets[i]/'
    refuse 's/lookup(\&t.buckets\[i\]/lookup(\&t.buckets/'
    refuse 's/lookup(\&t.buckets\[i\]/lookup(\&t.buckets[false]/'
    refuse 's/lookup(\&t.buckets\[i\]/lookup(\&t.buckets[i][0]/'
    refuse 's/let removed =/let leaked = a.buckets[0]; let removed =/'
    refuse 's/let removed =/let leaked = a.buckets[0][0].1; let removed =/'
    refuse 's/let removed =/let leaked = a.buckets[0][0].0.data; let removed =/'
    refuse 's/let removed =/a.buckets[0] = vec_new(); let removed =/'
    refuse 's/\.0\.code == 6/.0.absent == 6/'
    refuse 's/\[b\]\[i\]\.1.len()/[b][i].0.len()/'
    refuse 's/\[b\]\[i\]\.1.len()/[b][true].1.len()/'
    refuse 's/\&t.buckets\[b\]\[i\]\.1/\&mut t.buckets[b][i].1/'
    refuse 's/\&t.buckets\[b\]\[i\]\.1/\&t.buckets[b][i].2/'
    refuse 's/\&t.buckets\[b\]\[i\]\.1/\&t.buckets[b][i].0/'
    refuse 's/matches(\&a.buckets\[2\]\[1\]\.0/matches(\&a.buckets[2][1].1/'
    refuse 's/vec_push(\&mut x.buckets\[1\], removed)/vec_push(\&mut x.buckets[1], x.buckets[0][0])/'
    refuse 's/vec_push(\&mut x.buckets\[1\], removed)/vec_push(\&mut x.buckets[1], removed); vec_push(\&mut x.buckets[0], removed)/'
    refuse 's/insert(\&mut a, i % 4, i)/insert(\&mut a, i % 4, a.buckets[2][1].0.code)/'
    traps 's/clone_payload(\&a, 2, 1)/clone_payload(\&a, 4, 1)/'
    traps 's/clone_payload(\&a, 2, 1)/clone_payload(\&a, 0, 3)/'
done
echo 'Owned bucket rows passed lookup, cloning, insertion, removal, 27 refusals and both bounds traps.'
