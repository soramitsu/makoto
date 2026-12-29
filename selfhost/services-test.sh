#!/bin/sh
# Run each program in a fresh directory using only disposable files.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-services.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/service.mkt" <<'MKT'
#[derive(Copy)]
struct Count { n: u8 }
fn twice(x: u8) -> u8 { return x * 2; }
fn first(data: &[u8; 3]) -> u8 { return data[0]; }
fn choose(flag: bool, x: u8) -> Count {
    let original: Count = Count { n: x };
    return if flag { Count { n: twice(x) } } else { original };
}
fn sample(data: &mut [u8], n: usize) -> i64 uses rand {
    let result_code = os_random(&mut data, n);
    return result_code;
}
fn main() uses fs, rand, time {
    let literal = b"\x61\0z";
    assert first(&literal) == 97;
    let x = first(&literal);
    assert (if false { twice(200) } else { x }) == 97u8;
    assert (if true { 10 } else { x }) == 10u8;
    let changed = choose(true, 6);
    let same = choose(false, 6);
    assert changed.n == 12 && same.n == 6;
    let mut bytes: [u8; 513] = [61; 513];
    assert sample(&mut bytes, 0) == 0;
    assert bytes[0] == 61 && bytes[512] == 61;
    assert sample(&mut bytes, 514) < 0;
    assert bytes[0] == 61 && bytes[512] == 61;
    assert sample(&mut bytes, 512) == 0;
    assert bytes[512] == 61;
    let now = os_steady_ms();
    assert now >= 0;
    assert os_sleep_until(0) == 0;
    assert os_sleep_until((now as u64) + 2) == 0;
    assert os_steady_ms() >= now + 2;
    assert os_unix_ms() > 0 && os_unix_seconds() > 0;
    assert os_sleep_ms(1) == 0;
    let f = os_tempfile();
    let g = os_tempfile();
    assert f > 0 && g > 0 && f != g;
    assert os_read(f, &mut bytes, 0, 1) == 0;
    assert os_write(f, b"hello", 0, 5) == 5;
    assert os_read_at(g, &mut bytes, 0, 2, 1) == 0;
    assert os_read_at(f, &mut bytes, 0, 2, 1) == 2;
    assert bytes[0] == 101 && bytes[1] == 108;
    assert os_write(f, b"!", 0, 1) == 1;
    assert os_sync(f) == 0;
    assert os_read_at(f, &mut bytes, 0, 2, 5) == 1;
    assert bytes[0] == 33;
    assert os_read(f, &mut bytes, 0, 2) == 0;
    assert os_close(f) == 0;
    assert os_write(f, b"!", 0, 1) < 0;
    assert os_close(g) == 0;
    assert os_unlink(b"tmp", 3) < 0;
    let file = os_open(b"tmp", 3, 1);
    assert file > 0;
    assert os_unlink(b"tmp", 4) < 0;
    assert os_unlink(b"tmp\x00x", 5) < 0;
    assert os_unlink(b"tmp!", 3) == 0;
    assert os_open(b"tmp", 3, 0) < 0;
    assert os_close(file) == 0;
}
MKT
reject() {
    status=0
    printf '%s\n' "$1" | "$compiler" > "$tmp/refused.c" 2> "$tmp/err" || status=$?
    if [ "$status" != 1 ]; then echo "Expected rejection of $1" >&2; exit 1; fi
}
for compiler do
    "$compiler" < "$tmp/service.mkt" > "$tmp/service.c"
    cc -std=c11 -Werror=return-type "$tmp/service.c" -o "$tmp/test"
    (cd "$tmp" && ./test && test ! -e tmp)
    reject 'fn use_bytes(b: &[u8; 2]) {} fn main() { let source = b"abc"; use_bytes(&source); }'
    reject 'fn use_bytes(b: &[u8; 3]) {} fn main() { let source = b"\x61"; use_bytes(&source); }'
    reject 'fn use_bytes(b: &mut [u8; 3]) {} fn main() { let source = b"abc"; use_bytes(&mut source); }'
    reject 'fn use_bytes(b: &[u8; 3]) {} fn f(s: &[u8]) { use_bytes(&s); } fn main() {}'
    reject 'fn main() { let x: u8 = 5; assert (if true { x } else { 256 }) == 5; }'
    reject 'fn main() { let x: u8 = 5; assert (if true { x } else { 5u32 }) == 5; }'
    reject 'fn main() uses io { let n = os_steady_ms(); }'
    reject 'fn main() uses time { let n = os_tempfile(); }'
    reject 'fn main() uses rand { let n = os_unix_seconds(); }'
    reject 'fn main() uses fs { let mut b = [0u8; 1]; let n = os_random(&mut b, 1); }'
    reject 'fn main() uses io { let n = os_unlink(b"a", 1); }'
    reject 'fn main() uses rand { let b = [0u8; 2]; let n = os_random(&mut b, 1); }'
    reject 'fn main() uses rand { let mut b = [0u8; 2]; let n = os_random(&mut b, b.len()); }'
    reject 'fn main() uses rand { let mut b = [0u8; 2]; let n = os_random(&b, 1); }'
    reject 'fn main() uses time { let n = os_sleep_ms(0u64); }'
    reject 'fn main() uses time { let n = os_sleep_until(0u32); }'
    reject 'fn main() uses fs { let n = os_tempfile(1); }'
    reject 'fn main() uses time, time {}'
    reject 'fn main() uses rand, rand {}'
    reject 'fn os_tempfile() {} fn main() {}'
    reject 'fn f() uses time { let n = os_unix_ms(); } fn main() uses fs { f(); }'
    reject 'fn f() uses rand {} fn main() uses time { f(); }'
done
echo 'Random buffer bounds, clocks, anonymous files, unlink, conditional arms, literal loans and 22 refusals passed.'

