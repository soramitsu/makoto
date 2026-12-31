#!/bin/sh
# Grow, shift, read and release a vector of non-copyable pairs.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-vector.XXXXXXXX")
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
fn get(a: &Vec<Entry>, i: usize) -> usize {
    assert payload(&a[i].1) == 17;
    assert a[i].1.len() == 1;
    a[i].0.code
}
fn count(a: &Vec<Entry>) -> usize { a.len() }
fn add(a: &mut Vec<Entry>, n: usize) uses alloc {
    assert vec_try_reserve(&mut a, 1);
    vec_push(&mut a, build(n));
}
fn main() uses alloc {
    let mut a: Vec<Entry> = vec_new();
    assert count(&a) == 0;
    for i in 0..9 {
        add(&mut a, i);
    }
    assert count(&a) == 9;
    let removed: Entry = vec_remove(&mut a, 4);
    assert removed.0.code == 4;
    assert removed.1.len() == 1;
    assert get(&a, 4) == 5;
    let shifted = vec_remove(&mut a, 4);
    assert shifted.0.code == 5;
    assert count(&a) == 7;
    assert matches(&a[4].0, 6);
    assert payload(&a[4].1) == 17;
    assert lookup(&a, 6) == Some(4);
    assert lookup(&a, 5) == None;
    assert a[6].0.code == 8;
    assert a[0].1.len() == 1;
    let last = vec_remove(&mut a, 6);
    assert last.0.code == 8;
    assert count(&a) == 6;
    let mut singleton: Vec<Entry> = vec_new();
    add(&mut singleton, 78);
    let only = vec_remove(&mut singleton, 0);
    assert only.0.code == 78;
    assert singleton.len() == 0;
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
    refuse 's/let mut a: Vec<Entry>/let mut a: Vec<Foreign>/'
    refuse 's/fn count(a: \&Vec<Entry>)/fn count(a: \&Vec<Foreign>)/'
    refuse 's/let removed: Entry/let removed: Foreign/'
    refuse 's/let mut a: Vec<Entry>/let a: Vec<Entry>/'
    refuse 's/let mut a: Vec<Entry>/let mut a: Vec<u8>/'
    refuse 's/fn add(a: \&mut Vec<Entry>/fn add(a: \&Vec<Entry>/'
    refuse 's/, n: usize) uses alloc/, n: usize)/'
    refuse 's/vec_push(\&mut a, build(n))/vec_push(\&mut a, n)/'
    refuse 's/vec_push(\&mut a, build(n))/vec_push(\&a, build(n))/'
    refuse 's/vec_push(\&mut a, build(n))/vec_push(\&mut a, a[0])/'
    refuse 's/vec_push(\&mut a, build(n))/vec_extend_from_slice(\&mut a, \&a)/'
    refuse 's/let shifted = vec_remove/vec_remove/; /assert shifted/d'
    refuse 's/let shifted = vec_remove(\&mut a, 4)/let shifted = vec_remove(\&a, 4)/'
    refuse 's/let shifted =/let x = a; let shifted =/'
    refuse 's/let shifted =/let x = a[0]; let shifted =/'
    refuse 's/let shifted =/let x = a[0].0; let shifted =/'
    refuse 's/let shifted =/let x = a[0].1; let shifted =/'
    refuse 's/let shifted =/let x = \&a; let shifted =/'
    refuse 's/let shifted =/let x = \&mut a; let shifted =/'
    refuse 's/let shifted =/let x = Some(a); let shifted =/'
    refuse 's/let shifted =/a = a; let shifted =/'
    refuse 's/let shifted =/a[0] = build(5); let shifted =/'
    refuse 's/let shifted =/let x = count(a); let shifted =/'
    refuse 's/let shifted =/let x = count(\&mut a); let shifted =/'
    refuse 's/a\[i\].0.code/a[i].2.code/'
    refuse 's/a\[i\].0.code/a[i].1.code/'
    refuse 's/a\[i\].0.code/a[false].0.code/'
    refuse 's/a\[i\].1.len()/a[i].0.len()/'
    refuse 's/a\[i\].1.len()/a[i].1.len(1)/'
    refuse 's/fn main()/fn copy(a: Vec<Entry>) -> usize { a.len() } fn main()/'
    refuse 's/let shifted =/let key: \&Key = \&a[0].0; let shifted =/'
    refuse 's/let shifted =/let bytes: \&[u8] = \&a[0].1; let shifted =/'
    refuse 's/let shifted =/let x = \&a[0].1; let shifted =/'
    refuse 's/let shifted =/let x = \&mut a[0].0; let shifted =/'
    refuse 's/matches(\&a\[4\].0, 6)/matches(\&mut a[4].0, 6)/'
    refuse 's/matches(\&a\[4\].0, 6)/matches(\&a[4].1, 6)/'
    refuse 's/payload(\&a\[4\].1)/payload(\&a[4].0)/'
    refuse 's/payload(\&a\[4\].1)/payload(\&mut a[4].1)/'
    refuse 's/let shifted =/add(\&mut a, get(\&a, 0)); let shifted =/'
    refuse 's/let shifted =/add(\&mut a, a[0].0.code); let shifted =/'
    refuse 's/let shifted =/add(\&mut a, payload(\&a[0].1) as usize); let shifted =/'
    refuse 's/fn main()/fn collide(x: \&Key, a: \&mut Vec<Entry>) {} fn main()/; s/let shifted =/collide(\&a[0].0, \&mut a); let shifted =/'
    traps 's/matches(\&a\[4\].0, 6)/matches(\&a[7].0, 6)/'
    traps 's/payload(\&a\[4\].1)/payload(\&a[7].1)/'
    traps 's/get(\&a, 4)/get(\&a, 8)/'
    traps 's/a\[6\].0.code/a[7].0.code/'
    traps 's/vec_remove(\&mut a, 6)/vec_remove(\&mut a, 7)/'
    traps '/assert vec_try_reserve(\&mut a, 1)/d'
    traps 's/assert singleton.len() == 0;/assert singleton[0].0.code == 78;/'
done
echo 'Pair vectors passed growth, removal, field access, 42 refusals and seven runtime traps.'
