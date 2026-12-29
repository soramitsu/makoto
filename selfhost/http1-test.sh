#!/bin/sh
# Build and run the unmodified http1 library and its conformance
# package. The original root refers to the parent package by path "..".
set -eu
compiler=${1:?supply a bootstrap compiler}
package=${2:?supply a package driver}
checked=${3:?supply a checked compiler}
here=$(dirname "$0")
src=${HTTP1_DIR:-"$here/../libraries/http1"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-http1.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    printf 'http1 check failed (%s)\n' "$1" >&2
    exit 1
}

# A sample of the upstream corpus spanning all nine operations. Each
# record contains an operation byte, four little-endian u32 parameters,
# a little-endian u32 length and the request, response or payload.
{
    # host
    printf '\001\000 \000\000\000\020\000\000@\000\000\000\000\000\000\000/\000\000\000GET /healthz HTTP/1.1\r\nHost: localhost:8080\r\n\r\n'
    # leading lf
    printf '\001\000 \000\000\000\020\000\000@\000\000\000\000\000\000\000\023\000\000\000\nGET / HTTP/1.1\r\n\r\n'
    # utf8 name
    printf '\001\000 \000\000\000\020\000\000@\000\000\000\000\000\000\000\034\000\000\000GET / HTTP/1.1\r\nH\303\266st: a\r\n\r\n'
    # ok
    printf '\002\000 \000\000\000\020\000\000@\000\000\000\000\000\000\000(\000\000\000HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi'
    # status 600
    printf '\002\000 \000\000\000\020\000\000@\000\000\000\000\000\000\000\025\000\000\000HTTP/1.1 600 High\r\n\r\n'
    # content-length
    printf '\003\000 \000\000@\000\000\000\000\000\020\000\000\020\000\0205\000\000\000POST /x HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nhello'
    # content-length partial
    printf '\003\000 \000\000@\000\000\000\000\000\020\000\000\020\000\0203\000\000\000POST /x HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nhel'
    # minus sign
    printf '\003\000 \000\000@\000\000\000\000\000\020\000\000\020\000\0206\000\000\000POST /x HTTP/1.1\r\nHost: h\r\nContent-Length: -5\r\n\r\nhello'
    # chunked
    printf '\004\000 \000\000\000\000\000\000\000\000\020\000\000\020\000\020<\000\000\000HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n'
    # response over limit
    printf '\004\000 \000\000\000\000\000\000\n\000\000\000\000\020\000\020\047\000\000\000HTTP/1.1 200 OK\r\nContent-Length: 30\r\n\r\n'
    # json charset
    printf '\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\037\000\000\000application/json; charset=utf-8'
    # bearer tab
    printf '\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000Bearer\tabc'
    # cl overflow
    printf '\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\024\000\000\00018446744073709551616'
    # maker
    printf '\006\001\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\027\000\000\000/redemptions/op-1/maker'
    # query bad pct value
    printf '\006\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\t\000\000\000/x?id=%%zz'
    # zero out buffer
    printf '\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000/'
    # status 201 mode 0
    printf '\007\311\000\000\000\000\000\000\000p\021\001\000\003\000\000\000\005\000\000\000abc{}'
    # status 201 mode 1
    printf '\007\311\000\000\000\001\000\000\000p\021\001\000\003\000\000\000\005\000\000\000abc{}'
    # status 422 empty body mode 0
    printf '\007\246\001\000\000\000\000\000\000p\021\001\000\001\000\000\000\001\000\000\000v'
    # request bad method vec
    printf '\007\004\000\000\000\003\000\000\000p\021\001\000\001\000\000\000\001\000\000\000t'
    # cfg0 preflight wallet
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000v\000\000\000OPTIONS /v1/x HTTP/1.1\r\nHost: api.niue.test\r\nOrigin: https://wallet.niue.test\r\nAccess-Control-Request-Method: POST\r\n\r\n'
    # cfg0 preflight other origin
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000o\000\000\000OPTIONS /v1/x HTTP/1.1\r\nHost: api.niue.test\r\nOrigin: https://evil.test\r\nAccess-Control-Request-Method: POST\r\n\r\n'
    # cfg0 preflight headers
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\261\000\000\000OPTIONS /v1/x HTTP/1.1\r\nHost: api.niue.test\r\nOrigin: https://wallet.niue.test\r\nAccess-Control-Request-Method: GET\r\nAccess-Control-Request-Headers: Content-Type, X-Request-Id\r\n\r\n'
    # bad request head
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\037\000\000\000OPTIONS /x HTTP/1.1\nHost: a\r\n\r\n'
    # body 0 step 1
    printf '\t\001\000\000\000\000\000\020\000\000\020\000\000\000\020\000\000\017\000\000\0005\r\nhello\r\n0\r\n\r\n'
    # body 1 step 3
    printf '\t\003\000\000\000\000\000\020\000\000\020\000\000\000\020\000\000*\000\000\0003;a=b\r\nabc\r\n2 ; x\r\nde\r\n0\r\nX-T: 1\r\nY: 2\r\n\r\n'
    # body 5 step 3
    printf '\t\003\000\000\000\000\000\020\000\000\020\000\000\000\020\000\000\023\000\000\000ffffffffffffffff0\r\n'
} > "$tmp/records"
cat > "$tmp/expected" <<'RESULTS'
47 0 3 4 12 1 1 23 27 29 43
-4
-12
38 200 0 13 15 1 1 17 31 33 34
-13
48 1 5 1 0 0 full 68656c6c6f
48 1 5 1 0 0 partial 3
49 -20 0 1 0 0
47 2 0 1 1 13 3 616263
39 -25 0 1
0 0 1 0 11 12 16 1 1 -1 1 0 17 18 31 0 -20
0 0 0 0 0 -1 1 0 6 7 10 0 -20
0 0 0 0 0 -1 0 1 -20
23 1 23 2f726564656d7074696f6e732f6f702d312f6d616b6572 0 - 0 1 13 17
2 1 2 2f78 -40 1 6 9 -1
1 1 -43 0 - 0 -1
ok 59 485454502f312e312032303120437265617465640d0a782d74726163653a206162630d0a636f6e74656e742d6c656e6774683a20320d0a0d0a7b7d 57 201 1 2 same
ok 59 485454502f312e312032303120437265617465640d0a782d74726163653a206162630d0a636f6e74656e742d6c656e6774683a20320d0a0d0a7b7d 57 201 1 2 same
ok 68 485454502f312e312034323220556e70726f6365737361626c6520456e746974790d0a782d74726163653a20760d0a636f6e74656e742d6c656e6774683a20300d0a0d0a 68 422 1 0 same
fail
1 6163636573732d636f6e74726f6c2d616c6c6f772d6f726967696e3a2068747470733a2f2f77616c6c65742e6e6975652e746573740d0a6163636573732d636f6e74726f6c2d616c6c6f772d6d6574686f64733a204745542c20504f53542c205055542c2050415443482c2044454c4554452c204f5054494f4e530d0a6163636573732d636f6e74726f6c2d6d61782d6167653a20333630300d0a766172793a204f726967696e2c204163636573732d436f6e74726f6c2d526571756573742d4d6574686f642c204163636573732d436f6e74726f6c2d526571756573742d486561646572730d0a
-61
1 6163636573732d636f6e74726f6c2d616c6c6f772d6f726967696e3a2068747470733a2f2f77616c6c65742e6e6975652e746573740d0a6163636573732d636f6e74726f6c2d616c6c6f772d6d6574686f64733a204745542c20504f53542c205055542c2050415443482c2044454c4554452c204f5054494f4e530d0a6163636573732d636f6e74726f6c2d616c6c6f772d686561646572733a20436f6e74656e742d547970652c20582d526571756573742d49640d0a6163636573732d636f6e74726f6c2d6d61782d6167653a20333630300d0a766172793a204f726967696e2c204163636573732d436f6e74726f6c2d526571756573742d4d6574686f642c204163636573732d436f6e74726f6c2d526571756573742d486561646572730d0a
-4
1 15 5 68656c6c6f
1 42 5 6162636465
-31
RESULTS

host_build() {
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
}

for target in library conformance; do
    dir=$src
    if [ "$target" = conformance ]; then dir=$src/conformance; fi
    "$package" lock "$dir" > "$tmp/$target.lock"
    "$package" locked "$dir" "$tmp/$target.lock" > "$tmp/input"
    "$package" source "$dir" > "$tmp/discovered"
    cmp "$tmp/input" "$tmp/discovered"
    "$package" build-locked "$dir" "$tmp/$target.lock" > "$tmp/locked.c"
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    cmp "$tmp/locked.c" "$tmp/program.c"
    for mode in ordinary checked; do
        if [ "$mode" = checked ]; then "$checked" < "$tmp/input" > "$tmp/program.c"; fi
        host_build
        "$tmp/program" < "$tmp/records" > "$tmp/out"
        if [ "$target" = conformance ]; then
            cmp "$tmp/expected" "$tmp/out"
            status=0
            printf '\001\000' | "$tmp/program" > "$tmp/out" || status=$?
            [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] || fail "truncated $mode"
        else
            [ ! -s "$tmp/out" ] || fail "library $mode"
            if [ "$mode" = checked ]; then
                [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 146 ] || fail 'example count'
            fi
            "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/tests"
            "$tmp/tests" > "$tmp/out"
            [ ! -s "$tmp/out" ] || fail "tests $mode"
        fi
    done
done

# Change a postcondition in each original proof companion. Both are
# reached by the writer and CORS records in the checked application.
for mutation in \
    's/ensures 1 <= width(n) && width(n) <= 20/ensures width(n) > 20/' \
    's/ensures clear_before(list, 0) &&/ensures !clear_before(list, 0) \&\&/'
do
    sed "$mutation" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then fail "$mutation"; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    host_build
    status=0
    "$tmp/program" < "$tmp/records" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 101 ] || fail "$mutation"
    grep -q 'Makoto runtime check failed' "$tmp/err" || fail "$mutation"
done

# Invoke public declarations through companion imports, with local
# helpers of the same name. Verify for-loop scope and both slice widths.
"$checked" > "$tmp/program.c" <<'MKT'
mod counts;
mod reset;
use reset::apply;
fn main() {
    let mut a = [0usize; 4];
    let mut b = [0u8; 4];
    apply(&mut a[1..3], &mut b[1..3]);
    assert a[0] == 0 && a[1] == 3 && a[2] == 4 && a[3] == 0;
    assert b[0] == 0 && b[1] == 0 && b[2] == 3 && b[3] == 0;
}
#file counts
fn next_value(i: usize) -> usize { i + 1 }
pub fn count(i: usize) -> usize { next_value(i) }
#file reset
fn next_value(i: usize) -> usize { i + 2 }
pub fn apply(a: &mut [usize], b: &mut [u8]) {
    for i in 0..a.len()
        invariant i <= a.len() && a.len() == old(a).len()
        invariant forall |k in 0..i| a[k] == k + OFFSET
    {
        a[i] = next_value(count(i));
        if i == 0 { continue; }
        b[i] = if a[i] == 4 { 3 } else { 5 };
        proof { if i == 1 { assert a[i] == 4; } else { assert false; } }
    }
}
#spec counts
pub const OFFSET: usize = 3;
pub spec fn below(n: int, hi: int) -> bool
    decreases hi - n
{
    if n >= hi { n == hi } else { below(n + 1, hi) }
}
pub fn count(i: usize) -> usize ensures result == i + 1;
#spec reset
use counts::count;
use counts::OFFSET;
use counts::below;
pub fn apply(a: &mut [usize], b: &mut [u8])
    requires a.len() == 2 && b.len() == 2
    ensures below(0, a.len())
    ensures forall |j in 0..a.len()| a[j] == OFFSET + j;
MKT
host_build
"$tmp/program"

# A nondecreasing model call, a false loop exit invariant, and invalid
# sub-loans must each trap before execution can report success.
trap_source() {
    printf '%s\n' "$2" | "$checked" > "$tmp/program.c"
    host_build
    status=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 101 ] || fail "$1"
    grep -q 'Makoto runtime check failed' "$tmp/err" || fail "$1"
}
trap_source measure 'mod m; fn main() { m::run(); } #file m pub fn run() {}
#spec m spec fn p(i: int,n: int) -> bool decreases n - i { p(i, n) }
pub fn run() ensures p(0, 1);'
trap_source invariant 'fn main() { for i in 0..2 invariant i < 2 { continue; } }'
trap_source bound 'fn f(a: &mut [usize]) {} fn main() { let mut a = [0usize; 3]; f(&mut a[2..4]); }'
trap_source order 'fn f(a: &mut [u8]) {} fn main() { let mut a = [0u8; 3]; f(&mut a[2..1]); }'

reject() {
    status=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || status=$?
    [ "$status" -eq 1 ] || fail "$1"
}
reject dup-import 'mod a; mod b; fn main() {} #file a pub fn f() {} #file b pub fn other() {} #spec a pub const T: usize = 1; #spec b use a::T; pub const T: usize = 2;'
reject dup-module 'mod a; mod b; fn main() {} #file a pub fn f() {} #file b pub fn f() {} #spec a pub fn f(); #spec b use a::f; pub fn f();'
reject dup-helper 'mod a; mod b; fn main() {} #file a pub fn f() {} #file b fn f() {} #spec a pub fn f(); #spec b use a::f; pub const T: usize = 0;'
reject dup-root 'mod a; use a::T; const T:usize=1; fn main() {} #file a pub fn f() {} #spec a pub const T: usize = 1;'
reject unknown-import 'mod a; mod b; fn main() {} #file a pub fn f() {} #file b pub fn g() {} #spec a const K: usize = 1; #spec b use a::K; pub fn g();'
reject stale-bind 'fn main(){for i in 0..1 {} assert i==1;}'
reject readonly 'fn main(){let a=[0usize;2];a[0]=1;}'
reject wrong-effect 'fn f() uses alloc requires true uses io {} fn main(){}'
reject early-exit 'fn f()->u8 {continue;} fn main() {}'
reject not-Option 'fn f()->u32 {4} fn g()->Option<u32>{let a:u32=f()?;Some(a)} fn main(){}'
reject for-shadow 'fn main() { let i: usize = 1; for i in 0..3 {} }'
reject for-write 'fn main() { for i in 0..2 { i = 0; } }'
reject usize-as-word 'fn f(a: &[u64]) {} fn main() { let x = [0usize; 2]; f(&x); }'
reject alias 'fn f(a: &mut [usize], b: &[usize]) {} fn main() { let mut x = [0usize; 2]; f(&mut x[1..2], &x); }'
reject hidden-effect 'fn f() requires true uses io { println(); } fn main() { f(); }'
reject invalid-proof 'fn main() uses io { proof { if false { println(); } } }'
reject mutual 'mod m; fn main() {} #file m pub fn f() {} #spec m spec fn x() -> bool { y() } spec fn y() -> bool { x() }'
printf 'Makoto HTTP/1, nine conformance operations, module imports and proof checks passed\n'
