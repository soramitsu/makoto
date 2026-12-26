#!/bin/sh
# Compile each pinned source closure twice, including every companion.
set -eu
compiler=$1
package=$2
checked=$3
catalog=${4:-}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { printf 'record loan regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O0 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/test"
}
exercise() {
    for tool in "$compiler" "$checked"; do
        build "$tool" "$1"
        "$tmp/test" || fail "$1"
    done
}
trap_check() {
    build "$checked" "$tmp/changed"
    status=0
    "$tmp/test" > "$tmp/log" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected trap"
}
mutate() {
    sed "$3" "$tmp/$1.input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/$1.input"; then fail "$2 missing mutation"; fi
    trap_check "$2"
}

library() {
    printf 'makoto-seed/1 sha256:%s\n' "$3" > "$tmp/pin"
    "$package" locked "$catalog/$1" "$tmp/pin" > "$tmp/$1.input"
    count=$(grep -c '^#\[test\]' "$tmp/$1.input" || :)
    [ "$count" -eq "$2" ] || fail "$1 test count"
    exercise "$tmp/$1.input"
}
if [ "$#" = 4 ]; then
    library arrayvec 2 fad2198d2ef2a00f21acddabd5c172325b87254f60ace88fe1bb8653a6c414d9
    library aead 2 e3ddf0a3c77750dd408c5e951a6b94a292c06feb9df95cf10626e8fec1a4932f
    [ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" -eq 10 ] || fail 'aead contract examples'
    library crc32fast 3 43ede2cfc0cd698ab2487076477851d78888d03d84929ee9e709a98ada3ee8f3
    library bytes 5 a72dcb74f25dafc63ebd6f3db34d5647982bf505f5cc5a01af4333adb8896fae

    # Changing just a proposed result or output tests the companion
    # independently of the executable body. Both polarities must run.
    mutate aead record-admits 's/, 7, 23) == Some(23usize)/, 7, 23) == Some(22usize)/'
    mutate aead record-forbids 's/, 7, 22) != Some(23usize)/, 7, 23) != Some(23usize)/'
    mutate aead bytes-admits '/^example /s/== Some(3usize);/== Some(2usize);/'
    mutate aead bytes-forbids 's/=> \[1, 2, 3\], 2usize, \[4, 5\]) != Some(3usize)/=> [1, 2, 3], 2usize, [4, 5]) != None/'
    mutate aead scalar-admits 's/truncate(3usize, 2usize) == 2usize/truncate(3usize, 2usize) == 3usize/'
    mutate aead scalar-forbids 's/truncate(3usize, 4usize) != 4usize/truncate(3usize, 4usize) != 3usize/'
    mutate crc32fast old-field 's/state.bytes == old(state).bytes + input.len()/state.bytes != old(state).bytes + input.len()/'
    mutate crc32fast input-limit 's/state.bytes + input.len() <= u64::MAX/state.bytes + input.len() > u64::MAX/'
    mutate bytes old-record 's/!result ==> buf == old(buf)/!result ==> buf != old(buf)/'
    mutate bytes subrange 's/== old(storage).subrange/!= old(storage).subrange/'
    echo "Four pinned record packages passed, including example and contract mutations."
fi

cat > "$tmp/direct" <<'MK'
#[derive(Copy)]
struct Counter { value: u32, dirty: bool }
fn read(c: &Counter) -> u32 { c.value }
fn inc(c: &mut Counter)
    requires c.value < u32::MAX
    ensures c.value == old(c).value + 1 && c.dirty
{
    c.value += 1;
    c.dirty = true;
}
fn reborrow(c: &mut Counter, limit: &Counter) -> bool {
    let n = read(&c);
    if n >= read(&limit) { return false; }
    inc(&mut c);
    true
}
fn main() {
    let mut a = Counter { dirty: false, value: 2 };
    let b = Counter { value: 3, dirty: false };
    let copy = a;
    let first = reborrow(&mut a, &b);
    let second = reborrow(&mut a, &b);
    assert first && !second && a.value == 3 && a.dirty;
    assert copy.value == 2 && !copy.dirty;
    let mut nested = a;
    nested.value -= 1;
    nested.value ^= 3;
    assert nested.value == 1 && a.value == 3;
}
MK
exercise "$tmp/direct"

must_trap() {
    printf '%s\n' "$2" > "$tmp/changed"
    trap_check "$1"
}
record='#[derive(Copy)] struct R { value: u8 }'
mutable='let mut r = R { value: 1 };'
must_trap unreachable 'fn main() { unreachable; }'
must_trap overflow "$record fn main() { $mutable r.value += 255; }"
must_trap underflow "$record fn main() { $mutable r.value -= 2; }"
must_trap unknown-limit 'fn f(a: &[u8]) ensures a.subrange(0, 2) == a {} fn main() { let a = [1u8]; f(&a); }'
must_trap reversed 'fn f(a: &[u8]) ensures a.subrange(1, 0) == a {} fn main() { let a = [1u8]; f(&a); }'

reject() {
    for tool in "$compiler" "$checked"; do
        status=0
        printf '%s\n' "$2" | "$tool" > "$tmp/bad.c" 2> "$tmp/err" || status=$?
        [ "$status" -eq 1 ] || fail "$1 expected rejection"
    done
}
reject alias "$record fn f(x:&mut R,y:&R) {} fn main() { $mutable f(&mut r,&r); }"
reject reversed-alias "$record fn f(x:&R,y:&mut R) {} fn main() { $mutable f(&r,&mut r); }"
reject both-exclusive "$record fn f(x:&mut R,y:&mut R) {} fn main() { $mutable f(&mut r,&mut r); }"
reject captured-alias "$record fn f(x:&mut R,y:u8) {} fn main() { $mutable f(&mut r,r.value); }"
reject immutable "$record fn f(x:&mut R) {} fn main() { let r = R { value: 1 }; f(&mut r); }"
reject strengthen "$record fn f(x:&mut R) {} fn bad(a:&R) { f(&mut a); } fn main() {}"
reject shared-write "$record fn f(x:&R) { x.value = 0; } fn main() {}"
reject local-write "$record fn main() { let r = R { value: 1 }; r.value = 0; }"
reject wrong-type "$record fn f(x:&mut R) { x.value += 1u16; } fn main() {}"
reject wrong-record "$record #[derive(Copy)] struct S { value: u8 } fn f(x:&S) {} fn main() { $mutable f(&r); }"
reject missing-field "$record fn f(x:&mut R) { x.other = 1; } fn main() {}"
reject constant-loan "$record fn f(x:&R) {} fn main() { f(&R { value: 1 }); }"
reject returned-loan "$record fn f(x:&R) -> &R { &x } fn main() {}"
reject local-loan "$record fn main() { $mutable let v:&mut R = &mut r; }"
reject hidden 'mod x; use x::R; fn f(r:&mut R) { r.value = 4; } fn main() {} #file x #[derive(Copy)] pub struct R { value:u8 }'
reject missing-import 'mod x; fn f(r:&R) {} fn main() {} #file x #[derive(Copy)] pub struct R { pub value:u8 }'
reject undeclared-import 'mod x; mod y; fn main() {} #file x pub fn f() {} #file y pub fn g() {} #spec x use y::Missing; pub fn f(); #spec y pub fn g();'
reject unreachable-token 'fn main() { unreachable true; }'
echo 'Record borrowing, snapshots, five runtime checks and 18 rejection controls passed.'
