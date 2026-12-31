#!/bin/sh
# An exclusive loan permits replacement while its owner remains live.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-loan.XXXXXXXX")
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
fn replace_entry(entry: &mut Entry) -> u8 uses alloc
    ensures entry.0.code == 5
    ensures entry.1.len() == 2
{
    assert entry.1.len() == 1;
    let mut bytes: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut bytes, 2);
    vec_push(&mut bytes, 12);
    vec_push(&mut bytes, 24);
    let previous = mem_replace(&mut entry.1, bytes);
    assert previous.len() == 1;
    previous[0]
}
fn forward(entry: &mut Entry) -> u8 uses alloc {
    replace_entry(&mut entry)
}
fn replace(chain: &mut Vec<Entry>, i: usize) -> u8 uses alloc {
    forward(&mut chain[i])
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
    let mut one = build(5);
    assert forward(&mut one) == 17;
    assert one.1.len() == 2;
    assert a.len() == 1;
    assert matches(&a[0].0, 7);
    assert a[0].1.len() == 0;
    vec_push(&mut a, build(5));
    assert forward(&mut a[1]) == 17;
    assert payload(&a[1].1) == 12;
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
    refuse 's/let mut one/let one/'
    refuse 's/\&mut Entry/\&Entry/g'
    refuse 's/fn forward(entry: \&mut Entry)/fn forward(entry: \&mut Foreign)/'
    refuse 's/replace_entry(\&mut entry)/replace_entry(entry)/'
    refuse 's/replace_entry(\&mut entry)/replace_entry(\&entry)/'
    refuse 's/forward(\&mut chain\[i\])/forward(\&chain[i])/'
    refuse 's/forward(\&mut chain\[i\])/forward(\&mut chain[i].1)/'
    refuse 's/forward(\&mut chain\[i\])/forward(\&mut chain[true])/'
    refuse 's/forward(\&mut chain\[i\])/forward(\&mut chain)/'
    refuse 's/fn replace(chain: \&mut Vec<Entry>/fn replace(chain: \&Vec<Entry>/'
    refuse 's/let mut one =/let p: \&mut Entry = \&mut a[0]; let mut one =/'
    refuse 's/let mut one =/let p = \&mut a[0]; let mut one =/'
    refuse 's/let mut one =/let p = Some(\&mut a[0]); let mut one =/'
    refuse 's/replace_entry(\&mut entry)/let alias = entry; replace_entry(\&mut entry)/'
    refuse 's/replace_entry(\&mut entry)/let alias = \&mut entry; replace_entry(\&mut entry)/'
    refuse 's/replace_entry(\&mut entry)/let alias = entry.1; replace_entry(\&mut entry)/'
    refuse 's/fn main()/fn leak(e: \&mut Entry) -> \&mut Entry { \&mut e } fn main()/'
    refuse 's/fn main()/fn leak(e: \&mut Entry) -> Entry uses alloc { e } fn main()/'
    refuse 's/fn main()/fn use_both(x: \&mut Entry, a: \&Vec<Entry>) {} fn main()/; s/let mut one =/use_both(\&mut a[0], \&a); let mut one =/'
    refuse 's/fn main()/fn use_both(x: \&mut Entry, y: \&mut Entry) {} fn main()/; s/let mut one =/use_both(\&mut a[0], \&mut a[0]); let mut one =/'
    refuse 's/fn main()/fn use_both(x: \&mut Entry, y: \&Key) {} fn main()/; s/let mut one =/use_both(\&mut a[0], \&a[0].0); let mut one =/'
    refuse 's/fn main()/fn use_both(x: \&mut Entry, y: \&[u8]) {} fn main()/; s/let mut one =/use_both(\&mut a[0], \&a[0].1); let mut one =/'
    refuse 's/fn main()/fn use_both(x: \&mut Entry, y: usize) {} fn main()/; s/let mut one =/use_both(\&mut a[0], a[0].0.code); let mut one =/'
    refuse 's/fn main()/fn use_both(x: \&mut Entry, y: usize) {} fn main()/; s/let mut one = build(5);/& use_both(\&mut one, one.1.len());/'
    traps 's/forward(\&mut a\[1\])/forward(\&mut a[2])/'
    traps 's/replace(\&mut a, 0)/replace(\&mut a, 2)/'
done
compiler=$2
traps 's/ensures entry.0.code == 5/ensures entry.0.code == 6/'
traps 's/ensures entry.1.len() == 2/ensures entry.1.len() == 1/'
echo 'Exclusive pair loans passed local and indexed writes, reborrowing, 24 refusals and four traps.'
