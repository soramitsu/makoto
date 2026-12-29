#!/bin/sh
# Constant lengths must agree across storage, loans, calls and repetition.
set -eu
seed=$1
pkg=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extents.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Named array length regression ($1)" >&2; exit 1; }
reject() {
    rc=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/reject.c" 2> "$tmp/err" || rc=$?
    [ "$rc" = 1 ] && [ -s "$tmp/err" ] || fail "$1"
}
run() {
    input=$1
    "$compiler" < "$input" > "$tmp/test.c" || fail "$input"
    shift
    "${CC:-cc}" -std=c11 -O1 "$@" -Werror=return-type "$tmp/test.c" -o "$tmp/test"
    "$tmp/test" || fail "$input"
}
printf 'makoto-seed/1 sha256:49973425632573e075c653e5ca10c3e666e4edcb3649c0037d0f542206a7b523\n' > "$tmp/url.lock"
"$pkg" locked "$catalog/url" "$tmp/url.lock" > "$tmp/url"
[ "$(grep -c '^example ' "$tmp/url")" -eq 26 ] || fail 'missing library examples'
# Also exercise the public API in an executable body in each mode.
cat > "$tmp/main" <<'MKT'
fn main() {
    let mut dst: [u8; 16] = [0; 16];
    let input = b"http://a";
    let result_url: url::Url = url::parse(&input, &mut dst);
    assert result_url.ok && result_url.len == 9 && dst[8] == 47;
    assert url::port_or_default(result_url) == 80;
}
MKT
sed -e "/^fn main() {}/r $tmp/main" -e '/^fn main() {}/d' "$tmp/url" > "$tmp/call"
cat > "$tmp/arrays" <<'MKT'
mod a; mod b;
fn main() { a::run(); b::run_b(); }
#file a
const N: usize = 0x4;
const Z: usize = 0;
fn read(x: &[u16; N]) -> u16 { return x[3]; }
pub fn run() {
    let empty: [u8; Z] = [0; Z];
    let x: [u16; N] = [7; N];
    let y: [u32; N] = [0, 1, 2, 3];
    let z: [u64; N] = [5; 4];
    assert empty.len() == 0 && read(&x) == 7 && y[2] == 2 && z[1] == 5;
}
#file b
const N: usize = 2usize;
pub fn run_b() {
    let x: [u8; N] = [1; N];
    assert x.len() == 2 && x[1] == 1;
}
MKT
for compiler in "$seed" "$checked"; do
    run "$tmp/arrays"
    run "$tmp/url" -DMAKOTO_TEST
    if [ "$compiler" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 26 ] || fail 'example runner'
    fi
    run "$tmp/call"
    reject absent 'fn main() { let x: [u8; N] = [0; N]; }'
    reject width 'const N: usize = 65536; fn main() { let x: [u8; N] = [0; N]; }'
    reject wrong-type 'const N: u32 = 1; fn main() { let x: [u8; N] = [0; N]; }'
    reject zero 'const N: usize = 0; fn main() { let x: [u8; N] = [0; 1]; }'
    reject fill 'const N: usize = 3; fn main() { let x: [u8; 4] = [0; N]; }'
    reject list 'const N: usize = 2; fn main() { let x: [u32; N] = [0,1,2]; }'
    reject alias 'const N: usize = 2; const M: usize = N; fn main() { let x: [u8; M] = [0; N]; }'
    reject duplicate 'const N: usize = 2; const N: usize = 3; fn main() { let x: [u8; N] = [0; 2]; }'
    reject dynamic 'fn f(n: usize) { let x: [u8; n] = [0; n]; } fn main() {}'
    reject shadow 'const N: usize = 1; fn main() { let N: usize = 2; let x: [u8; N] = [0; 1]; }'
    reject peer 'mod a; mod b; fn main() {} #file a const N: usize = 2; #file b pub fn run() { let x: [u8; N] = [0; 2]; }'
    reject loan 'const N: usize = 4; fn f(x: &[u8; N]) {} fn main() { let x: [u8; 2] = [0; 2]; f(&x); }'
done
echo 'Named array lengths, URL parse and port checks, 26 checked examples and 12 refusals passed.'
