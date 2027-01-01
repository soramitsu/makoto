#!/bin/sh
# Moving byte-vector storage through an entry takes no new allocation.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-exchange.XXXXXXXX")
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
fn set_value(entry: &mut Entry, value: Vec<u8>) -> Vec<u8>
    ensures entry.1.len() == value.len()
{
    let previous = mem_replace(&mut entry.1, value);
    previous
}
fn replace_selected(chain: &mut Vec<Entry>, i: usize, value: Vec<u8>) -> Vec<u8> {
    let previous = set_value(&mut chain[i], value);
    previous
}
fn main() uses alloc {
    let mut a: Vec<Entry> = vec_new();
    assert vec_try_reserve(&mut a, 2);
    vec_push(&mut a, build(5));
    vec_push(&mut a, build(7));
    let mut fresh: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut fresh, 2);
    vec_push(&mut fresh, 44);
    vec_push(&mut fresh, 45);
    let previous = replace_selected(&mut a, 1, fresh);
    assert previous.len() == 1;
    assert previous[0] == 17;
    assert payload(&a[1].1) == 44;
    assert matches(&a[1].0, 7);
    let mut removed = vec_remove(&mut a, 1);
    let prior = set_value(&mut removed, previous);
    assert removed.0.code == 7;
    assert removed.1.len() == 1;
    assert prior.len() == 2;
    assert prior[1] == 45;
    let empty: Vec<u8> = vec_new();
    let other = set_value(&mut a[0], empty);
    assert other[0] == 17;
    assert matches(&a[0].0, 5);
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
    refuse 's/entry: \&mut Entry/entry: \&Entry/'
    refuse 's/entry: \&mut Entry/entry: \&mut Foreign/'
    refuse 's/chain: \&mut Vec<Entry>/chain: \&Vec<Entry>/'
    refuse 's/let previous = mem_replace(\&mut entry.1, value);/& assert value.len() == 0;/'
    refuse 's/let previous = set_value(\&mut chain\[i\], value);/& assert value.len() == 0;/'
    refuse 's/let previous = set_value(\&mut chain\[i\], value);/& let again = set_value(\&mut chain[i], value);/'
    refuse 's/let previous = mem_replace(\&mut entry.1, value);/& let again = mem_replace(\&mut entry.1, value);/'
    refuse 's/let previous = replace_selected(\&mut a, 1, fresh);/& assert fresh.len() == 0;/'
    refuse 's/let previous = replace_selected(\&mut a, 1, fresh);/& let alias = replace_selected(\&mut a, 1, fresh);/'
    refuse 's/let previous = mem_replace/let alias = value; let previous = mem_replace/'
    refuse 's/let previous = mem_replace/let alias: Vec<u8> = value; let previous = mem_replace/'
    refuse 's/let previous = mem_replace/let mut alias: Vec<u8> = vec_new(); assert vec_try_reserve(\&mut alias, 1); let previous = mem_replace/'
    refuse 's/mem_replace(\&mut entry.1, value)/mem_replace(\&mut entry.1, \&value)/'
    refuse 's/set_value(\&mut chain\[i\], value)/set_value(\&mut chain[i], \&value)/'
    refuse 's/set_value(\&mut chain\[i\], value)/set_value(\&mut chain[i], chain[i].1)/'
    refuse 's/let previous = set_value(\&mut chain\[i\], value);/for k in 0..2 { let old = set_value(\&mut chain[i], value); } let previous = value;/'
    refuse 's/let previous = mem_replace(\&mut entry.1, value);/for k in 0..2 { let old = mem_replace(\&mut entry.1, value); } let previous = value;/'
    refuse 's/let previous = mem_replace(\&mut entry.1, value);/let previous = mem_replace(\&mut entry.0, value);/'
    refuse 's/fn main()/fn loose(value: Vec<u8>) -> Vec<u8> { value } fn main()/'
    refuse 's/fn main()/fn share(x: \&Entry, value: Vec<u8>) -> Vec<u8> { value } fn main()/'
    refuse 's/fn main()/fn surplus(x: \&mut Entry, value: Vec<u8>, data: \&[u8]) -> Vec<u8> { value } fn main()/'
    refuse 's/fn main()/fn first(value: Vec<u8>, x: \&mut Entry) -> Vec<u8> { value } fn main()/'
    refuse 's/fn main()/fn unrelated(x: \&mut Entry, bytes: Vec<u8>) -> bool { true } fn main()/'
    refuse 's/fn main()/fn two(x: \&mut Entry, value: Vec<u8>, other: Vec<u8>) -> Vec<u8> { value } fn main()/'
    traps 's/replace_selected(\&mut a, 1, fresh)/replace_selected(\&mut a, 2, fresh)/'
done
compiler=$2
traps 's/entry.1.len() == value.len()/entry.1.len() != value.len()/'
echo 'Entry value exchange passed, including two transfers without allocation, snapshots, 24 refusals and two traps.'
