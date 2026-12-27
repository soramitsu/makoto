#!/bin/sh
# Feed source streams directly, without a package resolver reordering them.
set -eu
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-modules.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Module graph regression ($1)" >&2; exit 1; }
reject() {
    rc=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    [ "$rc" = 1 ] && [ -s "$tmp/err" ] || fail "$1"
}
run() {
    "$compiler" < "$tmp/input" > "$tmp/input.c" || fail "$1"
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$tmp/input.c" -o "$tmp/test"
    "$tmp/test" || fail "$1"
}
for compiler in "$@"; do
    for order in 'a b c' 'c b a' 'b a c'; do
        {
            for module in $order; do printf 'mod %s;\n' "$module"; done
            printf 'fn main() { assert a::outer(5) == 6; }\n'
            for module in $order; do
                case "$module" in
                    a) echo '#file a use b::middle; pub fn outer(x: u8) -> u8 { return middle(x); }';;
                    b) echo '#file b pub fn middle(x: u8) -> u8 { return c::inner(x); }';;
                    c) echo '#file c pub fn inner(x: u8) -> u8 { return x + 1; }';;
                esac
            done
            echo '#spec a use c::LIMIT; pub fn outer(x: u8) -> u8 requires x < LIMIT ensures result > x;'
            echo '#spec c pub const LIMIT: u8 = 255;'
        } > "$tmp/input"
        run "$order"
    done
    cat > "$tmp/input" <<'MKT'
fn bump(buf: &mut [u8]) -> u8 {
    buf[0] += 1;
    return buf[0];
}
fn main() uses alloc {
    let mut bytes: [u8; 1] = [0; 1];
    let mut outer: Vec<u8> = vec_new();
    let reserved: bool = vec_try_reserve(&mut outer, 1);
    assert reserved;
    vec_push(&mut outer, 7);
    for i in 0..5 {
        if i == 2 { break; }
        let mut j: usize = 0;
        while j < 4 decreases 4 - j {
            let mut inner: Vec<u8> = vec_new();
            let space: bool = vec_try_reserve(&mut inner, 1);
            assert space;
            vec_push(&mut inner, 3);
            j += 1;
            if j == 2 { break; }
            let _ = bump(&mut bytes);
            let _ = bump(&mut bytes);
        }
        assert j == 2;
    }
    assert bytes[0] == 4;
    assert outer.len() == 1 && outer[0] == 7;
}
MKT
    run loops
    reject mixed-cycle 'mod a; mod b; mod c; fn main() {} #file a use b::mid; pub fn top() {} #file b pub fn mid() { c::endfn(); } #file c pub fn endfn() {} #spec a pub fn top(); #spec c use a::top; pub fn endfn();'
    reject type-cycle 'mod a; mod b; fn main() {} #file a use b::B; #[derive(Copy)] pub struct A { n: u8 } #file b use a::A; #[derive(Copy)] pub struct B { v: u8 }'
    reject proof-cycle 'mod a; mod b; fn main() {} #file a use b::g; pub fn f() {} #file b pub fn g() {} #spec b pub fn g(); #proof b lemma witness() { a::f(); }'
    reject self-import 'mod a; fn main() {} #file a use a::f; pub fn f() {}'
    reject hidden 'mod a; mod b; fn main() {} #file a use b::g; pub fn f() {} #file b fn g() {}'
    reject missing 'mod a; mod b; fn main() {} #file a use b::g; pub fn f() {} #file b pub fn h() {}'
    reject transitive 'mod a; mod b; mod c; fn main() {} #file a use b::f; pub fn g() { h(); } #file b use c::h; pub fn f() {} #file c pub fn h() {}'
    reject early 'fn main() { break; }'
    reject stale-loop 'fn main() { for j in 0..1 {} if true { break; } }'
    reject label 'fn main() { while true { break 1; } }'
    reject discard-use 'fn main() { let _ = 8u8; assert _ == 8; }'
    reject discard-mutable 'fn main() { let mut _ = 7u8; }'
    reject discard-owned 'fn main() uses alloc { let _ = vec_new(); }'
    reject discard-loan 'fn main() { let b = b"abc"; let _ = &b; }'
    reject discard-effects 'fn f() -> u8 uses io { return 1; } fn main() { let _ = f(); }'
done
echo 'Module import orders, nested loop exits, scalar discards and 15 rejection controls passed.'
