#!/bin/sh
# Removing entries moves the payload and drops the key on all exits.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-removal.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
struct Key { code: usize, data: Vec<u8> }
struct Other { code: usize, data: Vec<u8> }
type Foreign = (Other, Vec<u8>);
type Entry = (Key, Vec<u8>);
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
fn replace(chain: &mut Vec<Entry>, i: usize) -> u8 uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut bytes, 2);
    vec_push(&mut bytes, 12);
    vec_push(&mut bytes, 24);
    let previous = mem_replace(&mut chain[i].1, bytes);
    assert previous.len() == 1;
    previous[0]
}
fn erase_selected(chain: &mut Vec<Entry>, i: usize) -> Entry {
    let entry = vec_remove(&mut chain, i);
    entry
}
fn extract(chain: &mut Vec<Entry>, i: usize) -> Option<Vec<u8>> {
    if i >= chain.len() { return None; }
    let mut entry = erase_selected(&mut chain, i);
    let empty: Vec<u8> = vec_new();
    let previous = mem_replace(&mut entry.1, empty);
    assert entry.1.len() == 0;
    assert entry.0.code == 5;
    Some(previous)
}
fn discard(chain: &mut Vec<Entry>) {
    let ignored = extract(&mut chain, 0);
}
fn main() uses alloc {
    let mut a: Vec<Entry> = vec_new();
    assert vec_try_reserve(&mut a, 2);
    vec_push(&mut a, build(5));
    vec_push(&mut a, build(7));
    assert replace(&mut a, 0) == 17;
    assert matches(&a[0].0, 5);
    assert payload(&a[0].1) == 12;
    let empty: Vec<u8> = vec_new();
    let prior: Vec<u8> = mem_replace(&mut a[1].1, empty);
    assert prior[0] == 17;
    let selected = extract(&mut a, 0);
    match selected {
        Some(data) => { assert data.len() == 2; assert data[1] == 24; }
        None => { assert false; }
    }
    assert a.len() == 1;
    assert matches(&a[0].0, 7);
    assert a[0].1.len() == 0;
    let miss = extract(&mut a, 4);
    match miss {
        Some(unused) => { assert false; }
        None => { assert a.len() == 1; }
    }
    let gone = erase_selected(&mut a, 0);
    assert gone.0.code == 7;
    for i in 0..40 {
        vec_push(&mut a, build(5));
        discard(&mut a);
        assert a.len() == 0;
    }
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
    refuse 's/let entry = vec_remove(\&mut chain, i);/& let duplicate = entry;/'
    refuse 's/let entry = vec_remove(\&mut chain, i);/& assert vec_try_reserve(\&mut chain, 1);/'
    refuse 's/let entry = vec_remove(\&mut chain, i);/& vec_push(\&mut chain, entry);/'
    refuse 's/let entry = vec_remove(\&mut chain, i);/& let other = build(5);/'
    refuse 's/let mut entry = erase_selected/let entry = erase_selected/'
    refuse 's/let previous = mem_replace(\&mut entry.1, empty);/& assert empty.len() == 0;/'
    refuse 's/Some(previous)/Some(entry.1)/'
    refuse 's/Some(previous)/Some(entry)/'
    refuse 's/Some(previous)/Some(\&previous)/'
    refuse 's/erase_selected(chain: \&mut/erase_selected(chain: \&/'
    refuse 's/extract(chain: \&mut/extract(chain: \&/'
    refuse 's/erase_selected(\&mut a, 0)/erase_selected(\&a, 0)/'
    refuse 's/let ignored = extract(\&mut chain, 0);/extract(\&mut chain, 0);/'
    refuse 's/let ignored = extract(\&mut chain, 0);/& let alias = ignored;/'
    refuse 's/let ignored = extract(\&mut chain, 0);/& let alias: Option<Vec<u8>> = ignored;/'
    refuse 's/let ignored = extract(\&mut chain, 0);/& let x = vec_remove(\&mut chain, false);/'
    traps 's/erase_selected(\&mut a, 0)/erase_selected(\&mut a, 1)/'
done
echo 'Entry erasure passed hits, misses, 40 removal cycles, 16 refusals and a bounds trap.'
