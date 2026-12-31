#!/bin/sh
# Replace the payload of an entry in place, then move out the removed value.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-replace.XXXXXXXX")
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
fn extract(chain: &mut Vec<Entry>, i: usize) -> Option<Vec<u8>> uses alloc {
    let mut entry = vec_remove(&mut chain, i);
    let empty: Vec<u8> = vec_new();
    let previous = mem_replace(&mut entry.1, empty);
    assert entry.1.len() == 0;
    assert entry.0.code == 5;
    Some(previous)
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
    refuse 's/let mut entry =/let entry =/'
    refuse 's/let mut a: Vec<Entry>/let a: Vec<Entry>/'
    refuse 's/let previous = mem_replace(\&mut entry.1, empty)/let previous = mem_replace(\&entry.1, empty)/'
    refuse 's/\&mut entry.1, empty/\&mut entry.0, empty/'
    refuse 's/\&mut entry.1, empty/\&mut entry.1, \&empty/'
    refuse 's/\&mut entry.1, empty/\&mut entry.1, entry.1/'
    refuse 's/\&mut entry.1, empty/\&mut entry.1, vec_new()/'
    refuse 's/\&mut entry.1, empty/\&mut entry.1, empty, empty/'
    refuse 's/\&mut entry.1, empty/\&mut entry.1, previous/'
    refuse 's/let empty: Vec<u8>/let empty: Vec<u64>/'
    refuse 's/mem_replace(\&mut entry.1, empty);/& assert empty.len() == 0;/'
    refuse 's/mem_replace(\&mut chain\[i\].1, bytes);/& vec_push(\&mut bytes, 5);/'
    refuse 's/let previous = mem_replace(\&mut chain/let previous: Vec<u64> = mem_replace(\&mut chain/'
    refuse 's/fn replace(chain: \&mut Vec<Entry>/fn replace(chain: \&Vec<Entry>/'
    refuse 's/chain\[i\].1, bytes/chain[i].0, bytes/'
    refuse 's/chain\[i\].1, bytes/chain[i].2, bytes/'
    refuse 's/chain\[i\].1, bytes/chain[true].1, bytes/'
    refuse 's/chain\[i\].1, bytes/chain[].1, bytes/'
    refuse 's/chain\[i\].1, bytes/chain[i].1, chain[i].1/'
    refuse 's/chain\[i\].1, bytes/chain[i].1, previous/'
    refuse 's/chain\[i\].1, bytes/chain[i], bytes/'
    refuse 's/Some(data) => .*/Some(data) => { let x = mem_replace(\&mut a[0].1, data); }/'
    refuse 's/let prior: Vec<u8> = mem_replace(\&mut a\[1\].1, empty);/for i in 0..2 { let prior = mem_replace(\&mut a[i].1, empty); }/; /assert prior\[0\]/d'
    refuse 's/let prior: Vec<u8> = mem_replace(\&mut a\[1\].1, empty);/let prior = mem_replace(\&mut a[1].1, empty); let again = mem_replace(\&mut a[1].1, empty);/'
    traps 's/replace(\&mut a, 0)/replace(\&mut a, 2)/'
    traps 's/\&mut a\[1\].1, empty/\&mut a[2].1, empty/'
done
echo 'Payload exchange passed, including stored and removed entries, 24 refusals and two bounds traps.'
