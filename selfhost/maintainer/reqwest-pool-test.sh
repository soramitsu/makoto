#!/bin/sh
# Link the pinned pool records and helper functions in a temporary
# module. Keep their signatures, contracts and bodies intact.
set -eu
regular=$1
checked=$2
src=$3/reqwest/src
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pool.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
{
    cat <<'MKT'
mod pool;
fn main() uses alloc, thread {
    assert pool::check_slots(2);
    assert pool::check_slots(0);
    assert !pool::check_slots(usize::MAX);
}
#file pool
MKT
    sed -n '/^fn zero_stats(/,/^}/p; /^fn inc(/,/^}/p; /^fn drain_locked(/,/^}/p; /^fn stats_locked(/,/^}/p; /^fn count_locked(/,/^}/p; /^const C_/p; /^fn zeros_.*(/,/^}/p' "$src/rq_client.mkt"
    sed -n '/^#\[derive(Copy)\]$/{N; /struct Taken {/p;}' "$src/rq_client.mkt"
    sed -n '/^struct Taken {/,/^}/ { /struct Taken {/!p; }' "$src/rq_client.mkt"
    sed -n '/^#\[derive(Copy)\]$/{N; /struct Placed {/p;}' "$src/rq_client.mkt"
    sed -n '/^struct Placed {/,/^}/ { /struct Placed {/!p; }' "$src/rq_client.mkt"
    sed -n '/^fn key_matches(/,/^}/p; /^fn write_key(/,/^}/p; /^fn take_locked(/,/^}/p; /^fn put_locked(/,/^}/p;
        /^fn take_cell(/,/^}/p; /^fn put_cell(/,/^}/p; /^fn count_cell(/,/^}/p; /^fn stats_cell(/,/^}/p' "$src/rq_client.mkt"
    sed -n '/^pub fn zeroed(/,/^}/p' "$src/rq_bytes.mkt"
    cat <<'MKT'
pub fn check_slots(n: usize) -> bool uses alloc, thread {
    let hm: Option<Vec<i64>> = zeros_i64(n);
    let mut handles: Vec<i64> = match hm {
        Some(v) => v,
        None => { return false; }
    };
    let sm: Option<Vec<u64>> = zeros_u64(n);
    let since: Vec<u64> = match sm {
        Some(v) => v,
        None => { return false; }
    };
    let lm: Option<Vec<usize>> = zeros_usize(n);
    let key_lens: Vec<usize> = match lm {
        Some(v) => v,
        None => { return false; }
    };
    assert handles.len() == n;
    let keys: Vec<u8> = zeroed(n * KEY_WIDTH);
    let mut state: PoolState = PoolState { handles: handles, since: since, key_lens: key_lens, keys: keys, stats: zero_stats(), shut: false };
    assert state.keys.len() == n * KEY_WIDTH;
    assert state.since.len() == n && state.key_lens.len() == n;
    if n > 0 {
        state.handles[0] = 17i64;
        assert count_locked(&mut state, 1) == 1;
        let stats: PoolStats = stats_locked(&mut state);
        assert stats.opened == 1 && stats.idle == 1;
        assert drain_locked(&mut state) == 17i64;
    }
    assert drain_locked(&mut state) == 0i64;
    let cell: Option<Shared<Mutex<PoolState>>> = shared_try_new(Mutex::new(state));
    let p: Shared<Mutex<PoolState>> = match cell {
        Some(v) => v,
        None => { return false; }
    };
    if n == 2 {
        let a = zeroed(3);
        let first: Placed = put_cell(&p, a, 13, 52, 2);
        assert first.stored && first.evict == 0;
        let b = zeroed(3);
        let limited: Placed = put_cell(&p, b, 9, 50, 1);
        assert !limited.stored && limited.evict == 0;
        let c = zeroed(3);
        let second: Placed = put_cell(&p, c, 14, 53, 2);
        assert second.stored && second.evict == 0;
        let mut d = zeroed(3);
        d[0] = 3;
        let third: Placed = put_cell(&p, d, 15, 54, 2);
        assert third.stored && third.evict == 13;
        count_cell(&p, 1);
        let stats: PoolStats = stats_cell(&p);
        assert stats.idle == 2 && stats.opened == 2;
        let e = zeroed(3);
        let recent: Taken = take_cell(&p, e);
        assert recent.handle == 14 && recent.since == 53;
        let f = zeroed(3);
        let missing: Taken = take_cell(&p, f);
        assert missing.handle == 0;
        let mut g = zeroed(3);
        g[0] = 3;
        let other: Taken = take_cell(&p, g);
        assert other.handle == 15 && other.since == 54;
    }
    true
}
#spec pool
pub fn check_slots(n: usize) -> bool uses alloc, thread;
MKT
    sed -n '/^pub fn zeroed(/,/;$/p' "$src/rq_bytes.spec.mkt"
    sed -n '/^#\[derive(Copy)\]$/{N; /pub struct PoolStats {/p;}' "$src/rq_client.spec.mkt"
    sed -n '/^pub struct PoolStats {/,/^}/ { /pub struct PoolStats {/!p; }
            /^pub struct PoolState {/,/^}/p; /^pub const KEY_WIDTH:/p' "$src/rq_client.spec.mkt"
} > "$tmp/program"
fail() { echo "Pool failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@" "$tmp/monitor.c" -o "$tmp/program.bin"
}
# Observe storage transfers through the allocator boundary. Real heap
# calls still run in every case except the injected cell allocation failure.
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
#ifdef FAIL_CELL
#define malloc(n) ((void *)0)
#else
#define malloc(n) acquired(malloc(n))
#endif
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
reject() {
    sed "$1" "$tmp/program" > "$tmp/bad"
    if cmp -s "$tmp/bad" "$tmp/program"; then fail "unchanged $1"; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
    [ "$rc" = 1 ] || fail "$1"
    count=$((count+1))
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/program" > "$tmp/client.c"
    link
    "$tmp/program.bin" || fail "pool operations"
    sed 's/assert pool::check_slots/assert !pool::check_slots/g' "$tmp/program" > "$tmp/failure"
    "$tool" < "$tmp/failure" > "$tmp/client.c"
    link -DFAIL_CELL
    "$tmp/program.bin" || fail "failed allocation"
    count=0
    reject 's/let b = zeroed(3);/assert a.len() == 3; let b = zeroed(3);/'
    reject 's/put_cell(\&p, b,/put_cell(\&p, a,/'
    reject 's/put_cell(\&p, c,/put_cell(\&p, b,/'
    reject 's/let c = zeroed(3);/let c = b;/'
    reject 's/put_cell(\&p, c,/put_cell(\&p, \&c,/'
    reject 's/put_cell(\&p, c,/put_cell(\&p, c[0],/'
    reject 's/let f = zeroed(3);/let f = zeroed(e.len());/'
    reject 's/let f = zeroed(3);/let f = zeroed(keys.len());/'
    reject 's/let f = zeroed(3);/let f = zeroed(handles.len());/'
    reject 's/let f = zeroed(3);/assert state.shut; let f = zeroed(3);/'
    reject 's/let f = zeroed(3);/let alias = cell; let f = zeroed(3);/'
    reject 's/let f = zeroed(3);/let extra = p; let f = zeroed(3);/'
    reject 's/let f = zeroed(3);/let extra: Shared<Mutex<PoolState>> = match cell {Some(z)=>z,None=>{return false;}}; let f = zeroed(3);/'
    reject 's/let p: Shared/let mut p: Shared/'
    reject 's/Some(v) => v,/Some(v) => cell,/'
    reject 's/None => { return false; }/None => { false }/'
    reject 's/write_key(\&mut s.keys, slot, \&key)/write_key(\&mut s.keys, slot, \&s.keys)/'
    reject 's/write_key(\&mut s.keys, slot, \&key)/write_key(\&s.keys, slot, \&key)/'
    reject 's/write_key(\&mut s.keys, slot, \&key)/write_key(\&mut s.since, slot, \&key)/'
    reject 's/put_locked(\&mut s, key, handle/put_locked(\&mut s, key, key/'
    reject 's/pool.with_lock(move |s: \&mut PoolState| put_locked/pool.with_lock(|s: \&mut PoolState| put_locked/'
    reject 's/per_origin: u32) -> Placed {/per_origin: u32, more: \&[u8]) -> Placed {/'
    reject 's/fn inc(x: u64) -> u64 {/fn inc(x: u64) -> u64 { return inc(x);/'
done
printf 'Reqwest pool construction, counters, checkout, eviction, failure cleanup and %s refusals passed.\n' "$count"
