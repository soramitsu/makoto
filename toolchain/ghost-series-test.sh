#!/bin/sh
# Nested entry replacement uses two distinct call-entry snapshots.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-series.XXXXXXXX")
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
fn set_value(entry: &mut Entry, value: Vec<u8>, ghost xs: Seq<Entry>, ghost i: int) -> Vec<u8>
    requires 0 <= i && i < xs.len()
    requires xs[i].0.code == 7
    requires xs.len() == 2
    requires xs[0] != xs[1]
    requires xs.push(xs[0])[2] == xs[0]
    requires xs.push(xs[0]).len() == 3
    requires xs.update(0, xs[1])[0] == xs[1]
    requires xs.update(0, xs[1])[1] == xs[1]
    requires xs.subrange(1, 2)[0] == xs[1]
    requires xs.subrange(0, 1).concat(xs.subrange(1, 2)) == xs
    requires xs.subrange(0, 0).concat(xs) == xs
    requires xs.concat(xs).len() == 4
    requires xs.concat(xs)[i + 2] == xs[i]
    ensures xs[1] != xs[0]
    ensures xs[i].1.len() == 1
    ensures entry.1.len() == value.len()
{
    let previous = mem_replace(&mut entry.1, value);
    previous
}
fn replace(chain: &mut Vec<Entry>, i: usize, value: Vec<u8>, ghost xs: Seq<Vec<Entry>>, ghost b: int) -> Vec<u8>
    requires xs.len() == 4 && 0 <= b && b < 4
    requires xs[b].len() == chain.len()
    ensures xs[b].len() == 2
{
    let prior = set_value(&mut chain[i], value, old(chain)@, i as int);
    prior
}
fn update(t: &mut Table, b: usize, i: usize) {
    let empty: Vec<u8> = vec_new();
    let previous = replace(&mut t.buckets[b], i, empty, old(t).buckets@, b as int);
    assert previous.len() == 1;
    assert previous[0] == 17;
}
fn main() uses alloc {
    let mut a = table();
    assert vec_try_reserve(&mut a.buckets[2], 2);
    vec_push(&mut a.buckets[2], build(5));
    vec_push(&mut a.buckets[2], build(7));
    update(&mut a, 2, 1);
    assert a.buckets[2][1].1.len() == 0;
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
    refuse 's/ghost xs: Seq<Entry>/xs: Seq<Entry>/'
    refuse 's/ghost xs: Seq<Vec<Entry>>/xs: Seq<Vec<Entry>>/'
    refuse 's/ghost xs: Seq<Entry>/ghost xs: Seq<Key>/'
    refuse 's/ghost xs: Seq<Entry>/ghost xs: Seq<Missing>/'
    refuse 's/ghost xs: Seq<Entry>/ghost xs: Vec<Entry>/'
    refuse 's/ghost xs: Seq<Vec<Entry>>/ghost xs: Seq<Vec<Key>>/'
    refuse 's/ghost xs: Seq<Vec<Entry>>/ghost xs: Seq<Vec<Entry>/'
    refuse 's/ghost xs: Seq<Vec<Entry>>/ghost xs: Seq<Vec<Entry>>>/'
    refuse 's/old(chain)@/chain@/'
    refuse 's/old(chain)@/old(chain)/'
    refuse 's/old(chain)@/old(chain[i])@/'
    refuse 's/old(chain)@/old(chain).buckets@/'
    refuse 's/old(chain)@/old(other)@/'
    refuse 's/old(chain)@/xs/'
    refuse 's/old(chain)@/old(chain)@.subrange(0, 1)/'
    refuse 's/old(t).buckets@/old(t)@/'
    refuse 's/old(t).buckets@/old(t).buckets/'
    refuse 's/old(t).buckets@/old(t).missing@/'
    refuse 's/old(t).buckets@/old(t).buckets[0]@/'
    refuse 's/old(t).buckets@/t.buckets@/'
    refuse 's/old(t).buckets@/old(t.buckets)@/'
    refuse 's/let previous = mem_replace/let leak = xs.len(); let previous = mem_replace/'
    refuse 's/let previous = mem_replace/let leak = xs[0].1.len(); let previous = mem_replace/'
    refuse 's/let prior = set_value/let leak = xs[0].len(); let prior = set_value/'
    refuse 's/let prior = set_value/let leak = xs.len(); let prior = set_value/'
    refuse 's/let previous = mem_replace/let leak = xs; let previous = mem_replace/'
    refuse 's/let prior = set_value/let leak = xs; let prior = set_value/'
    refuse 's/old(chain)@, i as int/old(chain)@, value.len() as int/'
    refuse 's/xs.push(xs\[0\])/xs.push(true)/'
    refuse 's/xs.push(xs\[0\])/xs.push(xs)/'
    refuse 's/xs.push(xs\[0\])/xs.push(xs[0], xs[1])/'
    refuse 's/xs.push(xs\[0\])/xs.push()/'
    refuse 's/xs.update(0, xs\[1\])/xs.update(0)/'
    refuse 's/xs.update(0, xs\[1\])/xs.update(false, xs[1])/'
    refuse 's/xs.update(0, xs\[1\])/xs.update(0, true)/'
    refuse 's/xs.subrange(1, 2)/xs.subrange(1)/'
    refuse 's/xs.subrange(1, 2)/xs.subrange(1, false)/'
    refuse 's/xs.concat(xs)/xs.concat(xs[0])/'
    refuse 's/xs.concat(xs)/xs.concat()/'
    refuse 's/xs.concat(xs)/xs.concat(xs, xs)/'
    refuse 's/xs.push(xs\[0\])\[2\]/xs.push(xs[0])[true]/'
    refuse 's/let previous = mem_replace/let leak = xs.push(xs[0]); let previous = mem_replace/'
done
compiler=$2
traps 's/xs.len() == 4/xs.len() == 3/'
traps 's/xs\[b\].len() == 2/xs[b].len() == 1/'
traps 's/xs\[i\].1.len() == 1/xs[i].1.len() == 0/'
traps 's/xs\[i\].0.code == 7/xs[i].0.code == 4/'
traps 's/xs\[i\].0.code/xs[2].0.code/'
traps 's/xs\[b\].len() == 2/xs[4].len() == 0/'
traps 's/xs.push(xs\[0\])\[2\]/xs.push(xs[0])[3]/'
traps 's/xs.push(xs\[0\])\[2\]/xs.push(xs[1])[2]/'
traps 's/xs.update(0, xs\[1\])/xs.update(2, xs[1])/'
traps 's/xs.subrange(1, 2)/xs.subrange(1, 3)/'
traps 's/xs.subrange(1, 2)/xs.subrange(1, 0)/'
traps 's/concat(xs)\[i + 2\]/concat(xs)[i + 3]/'
echo 'Entry and bucket snapshots passed nested replacement, persistent updates, 56 refusals and 12 checked traps.'
