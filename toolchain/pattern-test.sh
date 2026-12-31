#!/bin/sh
# Exercise checked Option arms, bounded existence and byte prefix recursion.
set -eu
seed=${1:?supply ordinary compiler}
checked=${2:?supply checked compiler}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-pattern.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/good" <<'MKT'
mod probe;
mod counters;
fn force(item: Option<usize>) -> usize {
    let selected: usize = match item {
        Some(n) => n,
        None => unreachable,
    };
    selected
}
fn direct(value: Option<usize>, n: usize) -> bool
    ensures match value { Some(v) => result && v == n, None => !result && n == 0, }
{
    match value { Some(_) => true, None => false, }
}
fn main() {
    assert direct(Some(9), 9);
    assert !direct(None, 0);
    assert force(Some(5)) == 5;
    let value = probe::pick(3);
    let absent = probe::pick(0);
    assert probe::saw(b"abc") == 3;
    assert probe::saw(b"") == 0;
}
#file probe
pub fn pick(n: usize) -> Option<Entry> {
    if n == 0 { return None; }
    Some(Entry { value: n })
}
pub fn saw(data: &[u8]) -> usize { data.len() }
#file counters
pub fn id(x: usize) -> usize { x }
#spec probe
#[derive(Copy)]
pub struct Entry { pub value: usize, }
pub enum Kind { Empty, Nonempty, }
spec fn classify(n: usize) -> Kind {
    if n == 0 { Kind::Empty } else { Kind::Nonempty }
}
spec fn valid(item: Option<Entry>, n: usize) -> bool {
    match item {
        Some(e) => 0 < e.value <= n && classify(n) == Kind::Nonempty,
        None => !(exists |i in 0..n| exists |j in i..n| j == i),
    }
}
spec fn mirror(item: Option<Entry>, n: usize) -> bool {
    match item {
        None => n == 0,
        Some(e) => exists |i in 0..n, j in i..n| i == j && e.value == n,
    }
}
spec fn total(data: Seq<u8>) -> int
    decreases data.len()
{
    if data.len() == 0 { 0 } else {
        let last = counters::previous(data.len() as int);
        1 + total(data.subrange(0, last))
    }
}
pub fn pick(n: usize) -> Option<Entry>
    ensures valid(result, n) && mirror(result, n);
pub fn saw(data: &[u8]) -> usize
    ensures total(data@) == result;
#spec counters
pub spec fn previous(n: int) -> int { n - 1 }
pub fn id(x: usize) -> usize ensures result == x;
MKT

run() {
    "$compiler" < "$1" > "$work/main.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/main.c" -o "$work/probe"
    rc=0
    "$work/probe" </dev/null > "$work/out" 2> "$work/log" || rc=$?
    if [ "$rc" -ne "$2" ]; then echo "Expected status $2, got $rc" >&2; exit 1; fi
    if [ "$rc" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$work/log"; fi
}

change() {
    sed "$1" "$work/good" > "$work/change"
    if cmp -s "$work/good" "$work/change"; then echo "No edit for $1" >&2; exit 1; fi
}

refuse() {
    change "$1"
    rc=0
    "$compiler" < "$work/change" > "$work/bad.c" 2> "$work/err" || rc=$?
    if [ "$rc" -ne 1 ]; then echo "Expected refusal for $1, got $rc" >&2; exit 1; fi
}

for compiler in "$seed" "$checked"; do
    run "$work/good" 0
    change 's/force(Some(5))/force(None)/'
    run "$work/change" 101
    refuse 's/None => unreachable,/None => unreachable + 1,/'
    refuse 's/None => n == 0/Some(v) => v.value == 0/'
    refuse 's/None => n == 0/None => e.value == 0/'
    refuse 's/Some(e) => 0/Some(n) => 0/'
    refuse 's/Some(e) => 0/Some(e, b) => 0/'
    refuse 's/None => n == 0,/None => n == 0, None => true,/'
    refuse 's/Some(e) => 0/Some(e) => e.missing == n \&\& 0/'
    refuse 's/exists |j in i/exists |i in i/'
    refuse 's/exists |i in 0/exists |n in 0/'
    refuse 's/exists |i in 0/exists |i in true/'
    refuse 's/exists |i in 0/exists |i in i/'
    refuse 's/j == i)/j)/'
    refuse 's/Some(v) => result/Some(n) => result/'
    refuse 's/None => !result/None => v == 0 \&\& !result/'
    refuse 's/pub spec fn previous/spec fn previous/'
    refuse 's/subrange(0, last)/subrange(0, true)/'
    refuse 's/subrange(0, last)/subrange(0, last, last)/'
    refuse '/decreases data.len()/d'
done

# The true branch must bind the selected value, empty existential
# ranges are false and each dependent domain uses the outer binder.
compiler=$checked
for edit in 's/Some(9), 9/Some(9), 8/' \
    's/n == 0,/n != 0,/' \
    's/0 < e.value/4 < e.value/' \
    's/!(exists/!!(exists/' \
    's/exists |i in 0..n, j in i/exists |i in 0..n, j in n/' \
    's/total(data@) == result/total(data@) != result/' \
    's/subrange(0, last)/subrange(0, last + 2)/' \
    's/subrange(0, last)/subrange(0, last + 1)/'
do
    change "$edit"
    run "$work/change" 101
done
echo 'Optional models, dependent ranges, enum results, byte prefixes and reached faults passed.'

