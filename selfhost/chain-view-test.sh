#!/bin/sh
# Observable map equality and persistent row updates must agree after growth.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-chain-view.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
mod dict;
fn main() uses alloc { dict::run(); }
#file dict
fn key(n: u8) -> Key uses alloc {
    let mut data: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut data, 1);
    vec_push(&mut data, n);
    Key { data: data }
}
fn item(n: u8, v: u8) -> Entry uses alloc {
    let k = key(n);
    let mut data: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut data, 1);
    vec_push(&mut data, v);
    (k, data)
}
fn inspect(t: &Table) {
    proof {
        assert t@.get(b"a") == Some(b"2");
        assert t@.get(b"b") == Some(b"3");
        assert !t@.contains_key(b"c");
        assert t.buckets[0]@ != t.buckets[1]@;
        assert t.buckets@ == t.buckets@.update(0, t.buckets[0]);
        assert t.buckets@ != t.buckets@.update(0, t.buckets[1]);
        assert t.buckets[1] == t.buckets[1];
        assert t@ == Map::empty().insert(b"b", b"3").insert(b"a", b"2");
    }
}
fn replace(chain: &mut Vec<Entry>, ghost xs: Seq<Vec<Entry>>, ghost b: int) uses alloc
    requires xs.len() == 2 && 0 <= b && b < 2
    requires chain@ == xs[b]@
    ensures xs.update(b, chain)[0] == chain
    ensures xs.update(b, chain)[1]@ == xs[1]@
    ensures xs.update(b, chain)[b]@ != xs[b]@
{
    assert vec_try_reserve(&mut chain, 1);
    vec_push(&mut chain, item(97, 50));
}
fn overwrite(entry: &mut Entry, value: Vec<u8>, ghost xs: Seq<Entry>, ghost i: int) -> Vec<u8>
    requires 0 <= i && i < xs.len()
    ensures result == old(entry).1
    ensures entry.0@ == old(entry).0@
    ensures entry.1@ == value@
    ensures xs.update(i, entry)[i] == entry
{
    let previous = mem_replace(&mut entry.1, value);
    previous
}
fn clear(chain: &mut Vec<Entry>, i: usize) -> Vec<u8>
    requires i < chain.len()
    ensures result == old(chain)[i].1
    ensures chain.len() == old(chain).len()
    ensures chain[i].0@ == old(chain)[i].0@
    ensures chain@ == old(chain)@.update(i, chain[i])
{
    let empty: Vec<u8> = vec_new();
    let previous = overwrite(&mut chain[i], empty, old(chain)@, i as int);
    previous
}
fn check_rows() uses alloc {
    let k = key(97);
    let value: Vec<u8> = vec_new();
    proof {
        assert from_pair(k, value) != empty_table();
        assert from_pair(k, value) == from_pair(k, value);
        assert k@.len() == 1;
        assert k@ == b"a";
    }
}
fn update(t: &mut Table) uses alloc {
    replace(&mut t.buckets[0], old(t).buckets@, 0);
}
pub fn run() uses alloc {
    check_rows();
    let mut t: Table = Table { buckets: [vec_new(), vec_new()] };
    proof { assert t@ == Map::empty(); }
    assert vec_try_reserve(&mut t.buckets[0], 1);
    vec_push(&mut t.buckets[0], item(97, 49));
    assert vec_try_reserve(&mut t.buckets[1], 1);
    vec_push(&mut t.buckets[1], item(98, 51));
    update(&mut t);
    inspect(&t);
    let old_value = clear(&mut t.buckets[0], 1);
    assert old_value.len() == 1;
    assert old_value[0] == 50;
    proof { assert t@.get(b"a") == Some(b""); }
}
#spec dict
struct Key { data: Vec<u8> }
type Entry = (Key, Vec<u8>);
struct Table { buckets: [Vec<Entry>; 2] }
impl Key {
    pub spec fn view(&self) -> Seq<u8> { self.data@ }
}
spec fn extend(xs: Vec<Entry>, n: int, m: Map<Seq<u8>, Seq<u8>>) -> Map<Seq<u8>, Seq<u8>>
    requires 0 <= n && n <= xs.len()
    decreases n
{
    if n == 0 { m } else {
        let k = xs[n - 1].0@;
        extend(xs, n - 1, m).insert(k, xs[n - 1].1@)
    }
}
spec fn empty_table() -> Table {
    Table { buckets: [[], []] }
}
spec fn from_pair(k: Key, v: Vec<u8>) -> Table {
    if k@.len() == 1 {
        Table { buckets: [[(k, v), (k, v)], []] }
    } else {
        Table { buckets: [[], [(k, v)]] }
    }
}
impl Table {
    pub spec fn view(&self) -> Map<Seq<u8>, Seq<u8>> {
        let start = Map::empty::<Seq<u8>, Seq<u8>>();
        let a = extend(self.buckets[0], self.buckets[0].len(), start);
        extend(self.buckets[1], self.buckets[1].len(), a)
    }
}
EOF
run() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/check.c" -o "$tmp/check"
    "$tmp/check"
}
change() {
    sed "$1" "$tmp/main" > "$tmp/edit"
    if cmp -s "$tmp/edit" "$tmp/main"; then echo "unused edit $1" >&2; exit 1; fi
    code=0
    "$compiler" < "$tmp/edit" > "$tmp/check.c" 2> "$tmp/log" || code=$?
}
refuse() {
    change "$1"
    if [ "$code" != 1 ]; then echo "expected refusal for $1" >&2; exit 1; fi
}
trap_check() {
    change "$1"
    if [ "$code" != 0 ]; then cat "$tmp/log" >&2; exit 1; fi
    run || code=$?
    if [ "$code" != 101 ]; then echo "expected trap for $1" >&2; exit 1; fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    run
    refuse 's/(k, v), (k, v)/(v, k), (k, v)/'
    refuse 's/(k, v), (k, v)/(k, true), (k, v)/'
    refuse 's/(k, v), (k, v)/(k, v), k/'
    refuse 's/\[\[\], \[\]\]/[[], [], []]/'
    refuse 's/\[\[\], \[\]\]/[[]]/'
    refuse 's/old(entry).0@/old(entry).2@/'
    refuse 's/old(chain)\[i\].1/old(chain)[false].1/'
    refuse 's/t.buckets@.update(0, t.buckets\[1\])/t.buckets@.update(0, true)/'
    refuse 's/\.update(b, chain)/.update(b)/'
    refuse 's/\.update(b, chain)/.update(b, xs)/'
    refuse 's/\.update(b, chain)/.update(b, true)/'
    refuse 's/\.update(b, chain)/.update(true, chain)/'
    refuse 's/\.update(b, chain)/.update(b, chain, b)/'
    refuse 's/\.update(b, chain)/.update(b, chain)[0]/'
    refuse 's/\.update(b, chain)/.unrelated(b, chain)/'
    refuse 's/\.update(b, chain)\[1\]@/.update(b, chain)[false]@/'
    refuse 's/\.update(b, chain)\[1\]@/.update(b, chain)[1]@@/'
    refuse 's/chain@ == xs\[b\]@/chain@ == xs[b]/'
    refuse 's/xs\[n - 1\]\.0@/xs[n - 1].2@/'
    refuse 's/xs\[n - 1\]\.1@/xs[n - 1].1/'
    refuse 's/view(\&self) -> Seq/bytes(\&self) -> Seq/'
    refuse 's/view(\&self) -> Map/content(\&self) -> Map/'
    refuse 's/view(\&self) -> Map/view(\&self, b: int) -> Map/'
    refuse 's/t@\.get(b"a")/t@.get(1)/'
done
compiler=$2
trap_check 's/Some(b"2")/Some(b"1")/'
trap_check 's/t@\.contains_key(b"c")/t@.contains_key(b"b")/'
trap_check 's/\.update(b, chain)\[1\]@/.update(b, chain)[0]@/'
trap_check 's/\.update(b, chain)\[0\]/.update(b, chain)[2]/'
trap_check 's/\.update(b, chain)\[0\]/.update(2, chain)[0]/'
trap_check 's/!= xs\[b\]@/== xs[b]@/'
trap_check 's/old(entry).0@/old(entry).1@/'
trap_check 's/old(chain)\[i\].1/old(chain)[0].1/'
trap_check 's/t.buckets@.update(0, t.buckets\[1\])/t.buckets@.update(2, t.buckets[1])/'
trap_check 's/from_pair(k, value) != empty_table()/from_pair(k, value) == empty_table()/'
echo 'Map views, row literals and replacement passed 48 refusals and ten traps.'

