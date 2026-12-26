#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aggregate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'aggregate regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/test"
}
exercise() {
    for tool in "$compiler" "$checked"; do
        build "$tool" "$1"
        "$tmp/test" || fail "$1"
    done
}
for name in sha1 sm3; do
    "$package" source "$catalog/$name" > "$tmp/$name"
    count=1
    if [ "$name" = sha1 ]; then count=2; fi
    [ "$(grep -c '^#\[test\]' "$tmp/$name")" -eq "$count" ] || fail "$name test count"
    exercise "$tmp/$name"
done

# A snapshot of a record must retain its old field contents. Returning,
# assigning and borrowing projections all preserve their declared widths.
cat > "$tmp/direct" <<'MK'
struct State { data: [u8;2], slots: [u32;3], tick: usize }
#[derive(Copy)]
struct Entry { tags: [u8;2], stamp: u32 }
fn construct() -> State
    ensures result.slots[0] == 10 && result.data.len() == 2 && result.tick == 0
{
    State { data: [1,2], tick: 0, slots: [10,20,30] }
}
fn touch(s: &mut State)
    ensures s.slots[1] == old(s).slots[1] + 5 && s.data[0] == old(s).data[1]
{
    s.slots[1] += 5;
    s.data[0] = s.data[1];
    s.tick += 1;
}
fn observe(tags: &[u8;2]) -> u8 { tags[0] }
fn change(tags: &mut [u8;2]) { tags[0] = 3; }
fn compare(bytes: &[u32;3]) -> bool { bytes[2] == 30 }
fn adjust(word: &mut [u32;3]) { word[0] = 50; }
fn forward(s: &mut State) {
    change(&mut s.data);
    adjust(&mut s.slots);
}
fn copy_bytes(src: &State) -> [u8; 2] { src.data }
fn copy_words(src: &State) -> [u32; 3] { src.slots }
struct Zero { a: [u8;0], b: [u32;0] }
fn main() {
    let mut s = construct();
    let z = Zero { a: [], b: [] };
    assert z.a.len() == 0 && z.b.len() == 0;
    let a0 = copy_bytes(&s);
    let w0 = copy_words(&s);
    let initial = s.data;
    let slots = s.slots;
    touch(&mut s);
    assert s.data[0] == 2 && initial[0] == 1 && s.slots[1] == 25 && slots[1] == 20;
    forward(&mut s);
    assert w0[0] == 10 && a0[0] == 1;
    assert observe(&s.data) == 3 && compare(&s.slots);
    assert s.slots[0] == 50;
    s.slots = slots;
    s.data = [7u8;2];
    assert s.slots[0] == 10 && s.data[0] == 7;
    let mut a = Entry { tags: s.data, stamp: 20 };
    let b = a;
    assert a == b;
    a.tags[0] += 1;
    assert a != b && b.tags[0] == 7 && a.tags[0] == 8;
}
MK
exercise "$tmp/direct"

trap_check() {
    sed "$3" "$tmp/$2" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$2"; then fail "$1 mutation"; fi
    build "$checked" "$tmp/mutant"
    status=0
    "$tmp/test" > "$tmp/error" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected trap"
}
trap_check pre sha1 's/requires 0 < bits < 32/requires 0 < bits < 1/'
trap_check companion sha1 's/result.bytes == 0/result.bytes == 1/'
trap_check old-byte direct 's/old(s).data\[1\]/old(s).data[0]/'
trap_check old-word direct 's/old(s).slots\[1\]/old(s).slots[0]/'
trap_check result direct 's/result.slots\[0\] == 10/result.slots[1] == 10/'
trap_check indexed-read direct 's/== 2 \&\& initial/== 2 \&\& s.data[2] == 1 \&\& initial/'
trap_check indexed-write direct 's/s.slots\[1\] +=/s.slots[3] +=/'
trap_check overflow direct 's/a.tags\[0\] += 1/a.tags[0] += 255/'

reject() {
    for tool in "$compiler" "$checked"; do
        status=0
        printf '%s\n' "$2" | "$tool" > "$tmp/bad.c" 2>"$tmp/error" || status=$?
        [ "$status" -eq 1 ] || fail "$1 expected rejection"
    done
}
plain='struct S { data:[u8;1], nums:[u32;2] }'
init='let mut s = S { data:[1], nums:[2,3] };'
reject missing "$plain fn main() { let s = S {data:[1]}; }"
reject duplicate "$plain fn main() { let s = S {data:[1],data:[2]}; }"
reject short "$plain fn main() { let s = S {data:[1],nums:[1]}; }"
reject wide "$plain fn main() { let s = S {data:[1u32],nums:[1,2]}; }"
reject copy "$plain fn main() { $init let b = s; }"
reject copied-loan "$plain fn f(s:&S) -> S { s } fn main() {}"
reject option "$plain fn f() -> Option<S> { None } fn main() {}"
reject inferred "$plain fn main() { let s = Some(S { data:[1], nums:[2,3] }); }"
reject alias "$plain fn f(a:&[u8], b:&mut [u8]) {} fn main() { $init f(&s.data, &mut s.data); }"
reject whole "$plain fn f(a:&S, b:&mut [u8]) {} fn main() { $init f(&s, &mut s.data); }"
reject captured "$plain fn f(a:&mut [u32], b:u32) {} fn main() { $init f(&mut s.nums, s.nums[0]); }"
reject forbidden "$plain fn f(s:&S) { s.data[0] = 0; } fn main() {}"
reject invalidated "$plain fn g(b:&mut [u8]) {} fn f(s:&S) { g(&mut s.data); } fn main() {}"
reject immutable "$plain fn main() { let s = S { data:[1], nums:[2,3] }; s.data = [0]; }"
reject wrong-field "$plain fn main() { $init s.data = [1,2]; }"
reject wrong-kind "$plain fn main() { $init s.nums = s.data; }"
reject wrong-parameter "$plain fn f(a:&[u8;2]) {} fn main() { $init f(&s.data); }"
reject wrong-loan "$plain fn f(a:&mut [u32;1]) {} fn main() { $init f(&mut s.nums); }"
reject wrong-target "$plain fn main() { $init let b:[u32;3] = s.nums; }"
reject wrong-result "$plain fn f(a:&S) -> [u8;2] { a.data } fn main() {}"
reject hidden 'mod a; use a::S; fn f(s:&S) -> u8 { s.data[0] } fn main() {} #file a pub struct S { data:[u8;1] }'
reject unsized 'struct Bad { data: &[u8] } fn main() {}'
reject nested 'struct Bad { data: [[u8;2];2] } fn main() {}'
reject too-big 'struct Bad { data: [u8;65536] } fn main() {}'
echo 'Record arrays passed both modes, including 3 package tests, 8 runtime faults and 24 rejection controls'
