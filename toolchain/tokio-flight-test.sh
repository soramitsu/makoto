#!/bin/sh
# Local clients of the original flight and wait modules, including
# both test functions and all examples from their pinned spec files.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-flight.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Flight failed ($1)" >&2; exit 1; }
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
mod flight;
mod wait;
use flight::Flight;
use flight::Outcome;
use flight::Turn;
use wait::WaitError;
fn main() uses io, alloc, time, thread {
    let none: Result<Flight, WaitError> = flight::flight(0);
    match none {
        Err(e) => print_uint(e.kind as u64),
        Ok(_) => print_uint(98),
    }
    let made: Result<Flight, WaitError> = flight::flight(8);
    match made {
        Ok(f) => {
            let other: Option<Flight> = f.clone();
            let mut bytes: Vec<u8> = vec_new();
            let room: bool = vec_try_reserve(&mut bytes, 1);
            vec_push(&mut bytes, 67);
            let first: Result<Turn, WaitError> = f.join(2);
            match first {
                Ok(leader) => {
                    let initially: bool = leader.seal();
                    let again: bool = leader.seal();
                    print_uint(if initially { 1 } else { 0 });
                    print_uint(if again { 1 } else { 0 });
                    let returned: Outcome = leader.finish(Outcome { ok: true, value: bytes, status: 0 });
                    print_uint(returned.value[0] as u64);
                }
                Err(e) => print_uint(e.kind as u64),
            }
            match other {
                Some(copy) => {
                    let second: Result<Turn, WaitError> = copy.join(2);
                    match second {
                        Ok(active) => {
                            let done: Outcome = active.outcome();
                            print_uint(if done.status == flight::ABANDONED { 1 } else { 0 });
                        }
                        Err(e) => print_uint(e.kind as u64),
                    }
                }
                None => print_uint(97),
            }
        }
        Err(e) => print_uint(e.kind as u64),
    }
}
MKT
{
    for tag in file spec; do
        ext=.mkt
        if [ "$tag" = spec ]; then ext=.spec.mkt; fi
        for name in flight wait; do
            printf '\n#%s %s\n' "$tag" "$name"
            cat "$catalog/tokio/src/$name$ext"
        done
    done
} >> "$tmp/root"
[ "$(grep -c '^example ' "$tmp/root")" -eq 34 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/root")" -eq 2 ] || fail tests
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/root" > "$tmp/client.c" || fail compile
    link
    out=$("$tmp/program") || fail cleanup
    [ "$out" = 510671 ] || fail "invalid, seal twice, publish, clone and abandon ($out)"
    link -DFAIL_CELL
    out=$("$tmp/program") || fail "allocation cleanup"
    [ "$out" = 54 ] || fail "allocation failure"
    link -DMAKOTO_TEST
    out=$("$tmp/program") || fail "original checks"
    [ "$out" = '111
10
210020011220' ] || fail "original order"
    for item in a_lone_caller_leads_and_the_next_caller_leads_again waiters_grant_in_arrival_order; do
        grep -Eq "^f_[0-9]+_$item\\(\\);" "$tmp/client.c" || fail "$item"
    done
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 34 ] || fail coverage
# Change a disposable client or companion. The package pins above
# remain intact. Both compilers enforce bounds and vector capacity.
fault() {
    sed "$1" "$tmp/root" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/root"; then fail "no change $1"; fi
    "$2" < "$tmp/invalid" > "$tmp/client.c" || fail "compile $1"
    link
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "runtime check $1"
}
for compiler in "$regular" "$checked"; do
    fault 's/returned.value\[0\]/returned.value[1]/' "$compiler"
    fault 's/vec_try_reserve(\&mut bytes, 1)/vec_try_reserve(\&mut bytes, 0)/' "$compiler"
done
fault 's/result.ok == done.ok/result.ok != done.ok/' "$checked"
fault 's/result ==> self.inner.lead/result ==> !self.inner.lead/' "$checked"
rejects=0
reject() {
    sed "$1" "$tmp/root" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/root"; then fail "no change $1"; fi
    for compiler in "$regular" "$checked"; do
        rc=0
        "$compiler" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "missed refusal $1"
    done
    rejects=$((rejects + 1))
}
reject 's/print_uint(returned.value/let again2: Outcome = leader.outcome(); print_uint(returned.value/'
reject 's/print_uint(returned.value/let again2: bool = leader.leads(); print_uint(returned.value/'
reject 's/print_uint(returned.value/let again2: usize = bytes.len(); print_uint(returned.value/'
reject 's/let returned: Outcome = leader.finish.*/print_uint(99);/'
reject 's/value: bytes, status: 0/value: \&bytes, status: 0/'
reject 's/let mut me: Turn = self;/let me: Turn = self;/'
reject 's/let mut me: Turn = self;/let mut me: Turn = self; let tag: bool = self.inner.lead;/'
reject 's/let mut me: Turn = self;/let mut me: Turn = self; let tag: bool = me.inner.lead;/'
reject 's/let Turn { inner } = me;/let Turn { inner } = me; let tag: bool = me.inner.lead;/'
reject 's/let Turn { inner } = me;/let Turn { inner } = self;/'
reject 's/let Turn { inner } = me;/let Turn { inner } = me; let Turn { inner2 } = me;/'
reject 's/let Turn { inner } = me;//'
reject 's/let lead: bool = self.inner.lead;/let lead: bool = self.inner.lead; if lead { return self.inner.got; }/'
reject 's/let mine: Vec<u8> = mem_replace.*/let mine: Vec<u8> = me.inner.got.value;/'
reject 's/mem_replace(\&mut me.inner.got.value/mem_replace(\&mut me.inner.wrong.value/'
reject 's/mem_replace(\&mut me.inner.got.value/mem_replace(\&mut me.inner.got.status/'
reject 's/lead: bool,/lead: u8,/'
reject 's/lead: bool,/lead: bool, spare: Vec<u8>,/'
reject 's/pub struct TurnInner/pub struct TurnInnerBad/'
reject 's/lead: bool,/lead: bool, spare: Outcome,/'
reject 's/let woken: Vec<u64> = cell.with_lock(move/let woken: Vec<u64> = cell.with_lock(/'
reject 's/wake_list(\&woken);/match copied { Some(v) => {} None => {} } wake_list(\&woken);/'
reject 's/s.value = v;/s.value = v; let rem: usize = v.len();/'
reject 's/s.value = v;/s.value = v; s.value = v;/'
reject 's/s.value = v;/s.value = \&v;/'
reject 's/s.value = v;/s.value = status;/'
reject 's/s.value = v;/s.value = copied;/'
reject 's/s.value = none;/s.value = none; s.value = none;/'
reject 's/let empty: Vec<u64> = vec_new();/match copied { Some(v) => {} None => {} } let empty: Vec<u64> = vec_new();/'
reject 's/let sealed: bool = seal_now/let again: Option<Vec<u8>> = copied; let sealed: bool = seal_now/'
reject 's/value: v },/value: \&v },/'
reject 's/let mut rounds: u64/let again: Turn = leader_turn(\&cell); let mut rounds: u64/'
reject 's/return Ok(follower_turn(last));/let t: Turn = follower_turn(last); return Ok(t);/'
reject 's/uses io, alloc, time, thread/uses io, alloc, time/'
reject 's/uses io, alloc, time, thread/uses io, time, thread/'
echo "Flight and wait passed both original tests, 34 proposals, clients, 4 runtime checks and $rejects refusals."
