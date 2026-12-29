#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extract.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Record transfers failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@" "$tmp/monitor.c" -o "$tmp/program"
}
# Observe storage transfers through the allocator boundary while preserving real heap calls.
cat > "$tmp/monitor.c" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdatomic.h>
#include <stdlib.h>
static _Atomic long owners;
static void *acquired(void *p) { if(p) ++owners; return p; }
static void *grow(void *p, size_t n) {
    if(!p) return acquired(realloc(NULL,n));
    if(!n) abort();
    return realloc(p,n);
}
static void release(void *p) { if(p) --owners; free(p); }
#define malloc(n) acquired(malloc(n))
#define calloc(n,size) acquired(calloc(n,size))
#define realloc(p,n) grow(p,n)
#define free(p) release(p)
#define main client_main
#include "client.c"
#undef main
int main(int argc, char **argv) {
    int rc=client_main(argc,argv);
    zfinish();
    return owners ? 42 : rc;
}
C
cat > "$tmp/client" <<'MKT'
#[derive(Copy)]
struct Problem { code: i64 }
struct Data { first: Vec<u8>, second: Vec<u8>, seq: u32 }
fn bytes(x: u8) -> Vec<u8> uses alloc {
    let mut a: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut a, 1);
    assert ok;
    vec_push(&mut a, x);
    a
}
fn data(n: u32, ok: bool) -> Result<Data,Problem> uses alloc {
    let one: Vec<u8> = bytes(1);
    let two: Vec<u8> = bytes(2);
    if ok {
        return Ok(Data { first: one, second: two, seq: n });
    }
    Err(Problem { code: -1 })
}
fn run(ok: bool, left: u32) -> Result<Data,Problem> uses alloc {
    let donor: Vec<u8> = bytes(3);
    let mut method: Vec<u8> = bytes(4);
    let mut i: u32 = left;
    while i > 0
        invariant i <= left
        decreases i
    {
        let r: Result<Data,Problem> = data(i, ok);
        let mut resp: Data = match r {
            Ok(v) => v,
            Err(e) => { return Err(e); }
        };
        if i == 1 {
            resp.seq = method[0] as u32;
            resp.second = donor;
            return Ok(resp);
        }
        let next: Vec<u8> = bytes(7);
        method = next;
        i -= 1;
    }
    Err(Problem { code: -2 })
}
fn inspect(ok: bool, n: u32) -> i64 uses alloc {
    let result0 = run(ok, n);
    match result0 {
        Ok(data0) => {
            assert data0.first.len() == 1 && data0.first[0] == 1;
            assert data0.second.len() == 1 && data0.second[0] == 3;
            return data0.seq as i64;
        }
        Err(problem) => { return problem.code; }
    }
}
fn main() uses alloc, io {
    let many: i64 = inspect(true, 4);
    let once: i64 = inspect(true, 1);
    let fail: i64 = inspect(false, 2);
    let empty: i64 = inspect(true, 0);
    assert many == 7 && once == 4;
    assert fail == -1 && empty == -2;
    print_uint(many as u64);
    print_uint(once as u64);
}
MKT

for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/client" > "$tmp/client.c" || fail compile
    link
    out=$("$tmp/program") || fail execution
    [ "$out" = 74 ] || fail "output $out"
done
sed 's/invariant i <= left/invariant i < left/' "$tmp/client" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail invariant
link
rc=0
"$tmp/program" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] || fail "unchecked invariant"
refused=0
reject() {
    sed "$1" "$tmp/client" > "$tmp/case"
    if cmp -s "$tmp/client" "$tmp/case"; then fail "no match $1"; fi
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/case" > "$tmp/client.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "accepted $1"
    done
    refused=$((refused+1))
}
reject 's/second: two/second: one/'
reject 's/first: one/first: two/'
reject 's/first: one/first: \&one/'
reject 's/second: two/second: \&two/'
reject 's/seq: n/seq: one.len() as u32/'
reject 's/seq: n/seq: two.len() as u32/'
reject 's/first: one/first: n/'
reject 's/first: one/third: one/'
reject 's/second: two/first: two/'
reject 's/Ok(v) => v/Ok(_) => v/'
reject 's/Ok(v) => v/Ok(v) => \&v/'
reject 's/Ok(v) => v/Ok(v) => donor/'
reject 's/Ok(v) => v/Ok(v) => r/'
reject 's/Ok(v) => v/Ok(v) => v.first/'
reject 's/Err(e) => { return Err(e); }/Err(e) => { return r; }/'
reject 's/if i == 1 {/if i == 2 { return r; } if i == 1 {/'
reject 's/if i == 1 {/match r { Ok(_) => {} Err(_) => {} } if i == 1 {/'
reject 's/let mut resp/let x = r; let mut resp/'
reject 's/let mut resp/let resp/'
reject 's/resp.second = donor;/resp.second = donor; let reused = donor.len();/'
reject 's/resp.second = donor;/resp.second = donor; resp.first = donor;/'
reject 's/resp.second = donor;/resp.second = resp.first;/'
reject 's/resp.second = donor;/resp.second = \&donor;/'
reject 's/resp.second = donor;/resp.seq = donor;/'
reject 's/resp.second = donor;/resp.bad = donor;/'
reject 's/return Ok(resp);/return Ok(\&resp);/'
reject 's/method = next;/method = next; let reused = next.len();/'
reject 's/method = next;/method = next; method = next;/'
reject 's/method = next;/method = method;/'
reject 's/method = next;/method = \&next;/'
reject 's/method = next;/method = i;/'
reject 's/let mut method/let method/'
reject 's/let mut i: u32/let next: Vec<u8> = bytes(7); let mut i: u32/; /        let next: Vec<u8> = bytes(7);/d'
reject 's/let mut i: u32/let r: Result<Data,Problem> = data(left, ok); let mut i: u32/; /        let r: Result<Data,Problem> = data(i, ok);/d'
cat > "$tmp/proposals" <<'MKT'
mod sample;
fn main() {}
#file sample
pub fn open(flag: Flag) -> Result<Data,Problem> {
    if !flag.ready { return Err(Problem { code: -1 }); }
    let values: Vec<u8> = vec_new();
    Ok(Data { bytes: values })
}
#spec sample
#[derive(Copy)]
pub struct Flag { pub ready: bool }
#[derive(Copy)]
pub struct Problem { pub code: i64 }
pub struct Data { pub bytes: Vec<u8> }
pub fn open(flag: Flag) -> Result<Data,Problem> uses alloc
    ensures match result { Ok(d) => flag.ready && d.bytes.len() == 0, Err(e) => !flag.ready && e.code == -1 };
example open(Flag { ready: false }) admits Err(Problem { code: -1 });
example open(Flag { ready: false }) forbids Err(Problem { code: 7 });
example open(Flag { ready: true }) admits Ok(Data { bytes: [] });
example open(Flag { ready: true }) forbids Ok(Data { bytes: [1] });
MKT
"$checked" < "$tmp/proposals" > "$tmp/client.c" || fail proposals
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 4 ] || fail coverage
link -DMAKOTO_TEST
"$tmp/program" || fail "accepted proposals"
for arm in 's/code: -1 });$/code: 1 });/' 's/forbids Ok(Data { bytes: \[1\] });/admits Ok(Data { bytes: [1] });/'; do
    sed "$arm" "$tmp/proposals" > "$tmp/case"
    "$checked" < "$tmp/case" > "$tmp/client.c" || fail "false proposal"
    link -DMAKOTO_TEST
    rc=0
    "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "unchecked proposal"
done
echo "Record transfers passed both builds, heap accounting, an invariant trap, four proposals, two changed proposals and $refused refusals."

