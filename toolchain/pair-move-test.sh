#!/bin/sh
# A by-value pair is consumed once, including on the error path.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-move.XXXXXXXX")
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
fn append(chain: &mut Vec<Entry>, entry: Entry) -> Result<(), AllocError> uses alloc
    ensures entry.0.code < 64
    ensures entry.1.len() == 1
{
    let mut count: usize = 1;
    if entry.0.code == 42 { count = 18446744073709551615; }
    let room = vec_try_reserve(&mut chain, count);
    if !room {
        return Err(AllocError {});
    }
    vec_push(&mut chain, entry);
    Ok(())
}
fn relay(chain: &mut Vec<Entry>, entry: Entry) -> bool uses alloc {
    let added = append(&mut chain, entry);
    match added {
        Err(_) => { return false; }
        Ok(_) => { return true; }
    }
}
fn consume(early: bool, entry: Entry) -> bool uses alloc
    ensures entry.1.len() == 1
{
    if early { return true; }
    entry.0.code == 5
}
fn main() uses alloc {
    let mut a: Vec<Entry> = vec_new();
    let e = build(3);
    assert relay(&mut a, e);
    assert !relay(&mut a, build(42));
    assert a.len() == 1;
    assert a[0].0.code == 3;
    assert consume(true, build(4));
    assert consume(false, build(5));
    let second = build(7);
    assert vec_try_reserve(&mut a, 1);
    vec_push(&mut a, second);
    assert a[1].0.code == 7;
    let shifted = vec_remove(&mut a, 0);
    assert relay(&mut a, shifted);
    assert a[0].0.code == 7;
    assert a[1].0.code == 3;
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
    refuse 's/let e = build(3);/let e = build(3); let alias = e;/'
    refuse 's/let e = build(3);/let e = build(3); let other = Some(e);/'
    refuse 's/assert relay(\&mut a, e);/assert relay(\&mut a, e); assert e.0.code == 3;/'
    refuse 's/assert relay(\&mut a, e);/assert relay(\&mut a, e); assert relay(\&mut a, e);/'
    refuse 's/assert relay(\&mut a, e);/assert relay(\&mut a, e); assert consume(false, e);/'
    refuse 's/assert relay(\&mut a, e);/for i in 0..2 { assert relay(\&mut a, e); }/'
    refuse 's/assert relay(\&mut a, e);/while consume(true, e) { break; }/'
    refuse 's/assert relay(\&mut a, e);/assert relay(\&mut a, \&e);/'
    refuse 's/assert relay(\&mut a, e);/assert relay(\&mut a, a[0]);/'
    refuse 's/assert relay(\&mut a, e);/assert relay(\&a, e);/'
    refuse 's/let added = append(\&mut chain, entry);/& assert entry.1.len() == 1;/'
    refuse 's/vec_push(\&mut chain, entry);/& vec_push(\&mut chain, entry);/'
    refuse 's/vec_push(\&mut chain, entry);/& assert entry.0.code == 3;/'
    refuse 's/vec_push(\&mut a, second);/& assert consume(false, second);/'
    refuse 's/vec_push(\&mut a, second);/vec_push(\&mut a, \&second);/'
    refuse 's/vec_push(\&mut a, second);/vec_push(\&mut a, second.0);/'
    refuse 's/fn consume(early: bool, entry: Entry) -> bool uses alloc/fn consume(early: bool, entry: Entry) -> bool/'
    refuse 's/entry: Entry) -> Result/entry: Foreign) -> Result/'
    refuse 's/entry: Entry) -> bool uses alloc/entry: Foreign) -> bool uses alloc/'
    refuse 's/let shifted = vec_remove(\&mut a, 0);/& assert consume(true, shifted);/'
done
compiler=$2
traps 's/entry.0.code < 64/entry.0.code < 42/'
traps 's/entry.1.len() == 1/entry.1.len() == 2/'
traps 's/entry.0.code < 64/entry.0.code != 3/'
echo 'Pair transfers passed growth, allocation refusal, early returns, 20 refusals and three postcondition traps.'
