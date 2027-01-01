#!/bin/sh
# Local clients of the original semaphore and wait modules, including
# both test functions and all examples from their pinned spec files.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-semaphore.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Semaphore failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@" "$tmp/monitor.c" -o "$tmp/program"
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

cat > "$tmp/root" <<'MKT'
mod semaphore;
mod wait;
use semaphore::Semaphore;
use semaphore::Permit;
use wait::WaitError;
fn main() uses io, alloc, thread, time {
    let made: Result<Semaphore, WaitError> = semaphore::new(3);
    match made {
        Ok(sem) => {
            let granted: Result<Permit, WaitError> = sem.acquire(3, 1);
            match granted {
                Ok(slot) => {
                    let amount: u64 = slot.units();
                    print_uint(amount);
                    let blocked: Result<Permit, WaitError> = sem.acquire(1, 1);
                    match blocked {
                        Ok(extra) => {
                            let unused: u64 = extra.release();
                            print_uint(99);
                        }
                        Err(elapsed) => print_uint(elapsed.kind as u64),
                    }
                    let queued: u64 = sem.waiting();
                    print_uint(queued);
                    let released: u64 = slot.release();
                    print_uint(released);
                }
                Err(error) => print_uint(99),
            }
            let cloned: Option<Semaphore> = sem.clone();
            match cloned {
                Some(other) => {
                    let free: u64 = other.available();
                    print_uint(free);
                    let closed: bool = other.close();
                    if closed { print_uint(1); } else { print_uint(0); }
                }
                None => print_uint(99),
            }
            let after: u64 = sem.available();
            print_uint(after);
        }
        Err(e) => print_uint(e.kind as u64),
    }
}
MKT
{
    for tag in file spec; do
        ext=.mkt
        if [ "$tag" = spec ]; then ext=.spec.mkt; fi
        for name in semaphore wait; do
            printf '\n#%s %s\n' "$tag" "$name"
            cat "$catalog/tokio/src/$name$ext"
        done
    done
} >> "$tmp/root"
[ "$(grep -c '^example ' "$tmp/root")" -eq 38 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/root")" -eq 2 ] || fail tests
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/root" > "$tmp/client.c" || fail compile
    link
    out=$("$tmp/program") || fail cleanup
    [ "$out" = 3203310 ] || fail "timeout, queue withdrawal, release, clone and close ($out)"
    link -DFAIL_CELL
    out=$("$tmp/program") || fail "allocation cleanup"
    [ "$out" = 4 ] || fail "allocation failure"
    link -DMAKOTO_TEST
    out=$("$tmp/program") || fail "original checks"
    [ "$out" = '1
2
6
3
1
210020011220' ] || fail "original order"
    for item in permits_are_handed_out_up_to_the_bound waiters_grant_in_arrival_order; do
        grep -Eq "^f_[0-9]+_$item\\(\\);" "$tmp/client.c" || fail "$item"
    done
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 38 ] || fail coverage
cat > "$tmp/bound" <<'MKT'
struct Reserve {
    bound: u64,
    used: u64,
} invariant |r| r.used <= r.bound
struct Box { state: Reserve, value: u64 }
impl Reserve {
    fn increase(&mut self, n: u64) {
        self.used = self.used + n;
    }
}
fn apply(s: &mut Box, n: u64) -> u64 {
    s.state.increase(n);
    s.state.used
}
fn main() uses io, thread {
    let x = Mutex::new(Box { state: Reserve { bound: 3, used: 1 }, value: 2 });
    let count: u64 = x.with_lock(|v: &mut Box| apply(&mut v, 2));
    print_uint(count);
}
MKT
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/bound" > "$tmp/client.c" || fail "compile bounded state"
    link
    out=$("$tmp/program") || fail "bounded state storage"
    [ "$out" = 3 ] || fail "bounded state"
done
fault() {
    sed "$1" "$tmp/bound" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/bound"; then fail "no change $1"; fi
    for compiler in "$regular" "$checked"; do
        "$compiler" < "$tmp/invalid" > "$tmp/client.c" || fail "compile $1"
        link
        rc=0
        "$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 101 ] || fail "runtime invariant $1"
    done
}
fault 's/used: 1/used: 4/'
fault 's/apply(\&mut v, 2)/apply(\&mut v, 3)/'
fault 's/self.used = self.used + n;/self.bound = 0;/'
rejects=0
reject() {
    sed "$1" "$tmp/bound" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/bound"; then fail "no change $1"; fi
    for compiler in "$regular" "$checked"; do
        rc=0
        "$compiler" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "missed refusal $1"
    done
    rejects=$((rejects + 1))
}
reject 's/r.used <= r.bound/r.used < r.bound/'
reject 's/r.used <= r.bound/r.used <= r.used/'
reject 's/r.used <= r.bound/r.used <= 7/'
reject 's/r.used <= r.bound/r.used <= q.bound/'
reject 's/r.used <= r.bound/r.used <= r.unknown/'
reject 's/r.used <= r.bound/r.used <= r.bound + 1/'
reject 's/r.used <= r.bound/r.used <= r.bound || true/'
reject 's/r.used <= r.bound/true/'
reject 's/used: u64/used: u32/'
reject 's/used: u64/pub used: u64/'
reject 's/struct Reserve/#[derive(Copy)] struct Reserve/'
reject 's/self.used = self.used + n;/self.used = match Some(n) { Some(k) => k, None => 0 }; /'
reject 's/s.state.increase(n);/s.state.used = n;/'
reject 's/s.state.increase(n);/s.state.increase(s.state.used);/'
reject 's/s.state.increase(n);/s.value.increase(n);/'
reject 's/s.state.increase(n);/s.missing.increase(n);/'
reject 's/fn increase/partial fn increase/'
reject 's/self.used = self.used + n;/while n != 0 { self.used = self.used + n; }/'
reject 's/self.used = self.used + n;/self.increase(n);/'
reject 's/n: u64) {/n: u64) uses thread {/;s/self.used = self.used + n;/let parked: i64 = task_park(n);/;s/n: u64) -> u64 {/n: u64) -> u64 uses thread {/'
reject 's/\&mut self/\&self/'
reject 's/\&mut Box/\&Box/g;s/apply(\&mut v/apply(\&v/'
reject 's/\&mut Box/\&mut Reserve/g'
reject 's/struct Box { state: Reserve/struct Box { state: Box/'
reject 's/struct Box { state: Reserve/struct Box { state: Option<Shared<Mutex<Reserve>>>/'
echo "Semaphore and wait passed 2 original tests, 38 proposals, public clients, 3 invariant traps and $rejects refusal cases."

