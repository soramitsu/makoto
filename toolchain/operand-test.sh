#!/bin/sh
# Check signed cast boundaries, ghost bytes and quantified captures.
set -eu
seed=${1:?supply ordinary compiler}
checked=${2:?supply checked compiler}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-operand.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/good" <<'MKT'
mod facts;
fn accepts(data: &[u8], count: usize) -> bool
    requires if count == 0 { data.len() == 0 } else { data.len() == count }
    ensures if result { count > 0 } else { count == 0 }
{
    count > 0
}
fn main() {
    facts::snapshots();
    assert accepts(b"k", 1);
    assert !accepts(b"", 0);
    let mut data: [u8; 4] = [3, 5, 7, 11];
    facts::replace(&mut data);
    assert data[1] == 19;
    let empty: [u8; 0] = [];
    assert empty.len() == 0;
    let n = facts::present(&data);
    assert match n { Some(k) => k == 4, None => false };
    let mut i: usize = 4;
    assert forall |i in 1..i| data[i] > 0;
    assert exists |i in 0..i| data[i] == 19;
    assert i == 4;
    assert (i8::MIN as i64) == -128;
    assert (i8::MAX as i64) == 127;
    assert (i16::MIN as i64) == -32768;
    assert (i16::MAX as i64) == 32767;
    let mut x: u64 = 0;
    while x < 65536
        decreases 65536 - x
    {
        let a = x as% i8 as i64;
        let b = x as% i16 as i64;
        let low: i64 = (x % 256) as i64;
        assert a == (if low < 128 { low } else { low - 256 });
        assert b == (if x < 32768 { x as i64 } else { (x as i64) - 65536 });
        assert (a as i8 as i64) == a;
        assert (b as i16 as i64) == b;
        x += 1;
    }
}
#file facts
fn keep(scratch: &mut [usize])
    ensures scratch == old(scratch)
{
    scratch[1] = 8;
}
fn stable(words: &mut [u64])
    ensures words == old(words)
{
    words[0] = 3;
}
pub fn snapshots() {
    let mut scratch = [2usize, 8usize];
    keep(&mut scratch);
    let mut words = [3u64, 9u64];
    stable(&mut words);
    let mut local = [5u8; 4];
    ghost let initial = local;
    local[1] = 19;
    proof { checked(initial, local); }
}
pub fn present(data: &[u8]) -> Option<usize> { Some(data.len()) }
pub fn replace(data: &mut [u8]) {
    ghost let before = data;
    data[1] = 19;
    assert data[1] != old(data)[1];
    assert data.len() == length(data);
    proof { checked(before, data); }
}
#spec facts
pub fn snapshots();
spec fn length(data: Seq<u8>) -> int { data.len() as int }
pub fn present(data: &[u8]) -> Option<usize>
    ensures match result {
        Some(n) => n == data.len() && (forall |j in 0..n| j < n),
        None => false,
    };
pub fn replace(data: &mut [u8])
    requires data.len() == 4 && data[1] == 5
    ensures data[1] == 19;
#proof facts
lemma checked(s: Seq<u8>, t: Seq<u8>)
    requires s.len() == 4 && t.len() == 4 && s[1] == 5 && t[1] == 19
    ensures s[1] == 5 && t[1] == 19
{
    assert facts::length(s) == 4;
    assert s[1] == 5;
    assert t[1] == 19;
}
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
    refuse 's/let empty: \[u8; 0\]/let empty: [u8; 1]/'
    refuse 's/old(data)/old(before)/'
    refuse 's/length(data);/length(true);/'
    refuse 's/ghost let before/ghost let data/'
    refuse 's/ghost let before/ghost let mut before/'
    refuse 's/ghost let before = data/ghost let before = before/'
    refuse 's/data\[1\] = 19/before[1] = 19/'
    refuse 's/data\[1\] = 19/data[1] = before[1]/'
    refuse 's/as% i8 as i64/as% i7 as i64/'
    refuse 's/exists |i in 0/exists |i in true/'
    refuse 's/assert i == 4/assert j == 4/'
    refuse 's/None => false }/None => k == 0 }/'
    refuse 's/ghost let initial = local/ghost let initial = initial/'
    refuse 's/local\[1\] = 19/initial[1] = 19/'
    # Only the checked build evaluates companion postconditions.
    [ "$compiler" = "$checked" ] || continue
    refuse 's/old(scratch)/old(words)/'
    refuse 's/old(scratch)/old(scratch, scratch)/'
    refuse 's/scratch == old/scratch <= old/'
    refuse 's/None => false,/None => n == 0,/'
    refuse 's/0\.\.n| j < n/0..n| j < k/'
    refuse 's/requires if count == 0/requires if result/'
    refuse 's/ensures if result/ensures if count/'
    refuse 's/ensures if result { count > 0 } else { count == 0 }/ensures if result { count > 0 }/'
done

compiler=$checked
for edit in 's/0\.\.n| j < n/0..n| j > n/' \
    's/exists |i in 0/exists |i in i/' \
    's/if result { count > 0/if result { count == 0/' \
    's/else { count == 0 }/else { count > 0 }/' \
    's/data.len() == count/data.len() != count/' \
    's/x as% i8/x as i8/' \
    's/x as% i16/x as i16/' \
    's/checked(initial, local)/checked(local, local)/' \
    's/scratch\[1\] = 8/scratch[1] = 7/' \
    's/words\[0\] = 3/words[0] = 0/' \
    's/!= old(data)/== old(data)/' \
    's/== length(data);/!= length(data);/' \
    's/checked(before, data)/checked(data, data)/' \
    's/1\.\.i| data/1..i + 1| data/'
do
    change "$edit"
    run "$work/change" 101
done
echo 'All 65536 signed cast pairs, ghost copies, quantified captures and conditional contracts passed.'

cat > "$work/good" <<'MKT'
mod buffer;
mod api;
fn main() {
    let v = buffer::fresh();
    assert api::check(&v, b"abc");
    assert !api::check(&v, b"abd");
}

#file buffer
pub fn fresh() -> Frame { Frame { data: [97,98,99], len: 3 } }
#file api
pub fn check(v: &buffer::Frame, data: &[u8]) -> bool {
    data.len() == 3 && data[0] == 97 && data[1] == 98 && data[2] == 99
}
#spec buffer
#[derive(Copy)]
pub struct Frame { pub data: [u8; 3], pub len: usize, }
pub spec fn initial() -> Frame { Frame { data: [97,98,99], len: 3 } }
pub fn fresh() -> Frame ensures result == initial();
#spec api
pub fn check(v: &buffer::Frame, data: &[u8]) -> bool
    requires v == buffer::initial()
    ensures if result { v.data.subrange(0, v.len) == data } else { data != v.data.subrange(0, v.len) };
example check(buffer::initial(), [97,98,99]) == true;
example check(buffer::initial(), [97,98,98]) != true;
MKT

# Exercise both orientations of equality and a model from another module.
run "$work/good" 0
[ "$(grep -c '^m_bool admitted=1;' "$work/main.c")" -eq 2 ]
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/main.c" -o "$work/examples"
"$work/examples"
refuse 's/pub spec fn initial/spec fn initial/'
refuse 's/v.data.subrange/v.len.subrange/'
refuse 's/v.data.subrange(0, v.len)/v.data.subrange(true, v.len)/'
refuse 's/check(buffer::initial()/check(buffer::fresh()/'
refuse 's/check(buffer::initial()/check(api::initial()/'
refuse 's/check(buffer::initial()/check(buffer::initial(1)/'
change 's/v.data.subrange(0, v.len)/v.data.subrange(0, v.len + 1)/'
run "$work/change" 101
change 's/data != v.data.subrange/data == v.data.subrange/'
run "$work/change" 101
echo 'Qualified model constructors and byte field subranges passed.'
