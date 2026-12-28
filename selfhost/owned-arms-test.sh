#!/bin/sh
# Lifetime and contract controls for byte-vector and linear outcomes.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-owned-arms.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "One-shot channel failed ($1)" >&2; exit 1; }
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
cat > "$tmp/bytes" <<'MKT'
struct Slot { value: Vec<u8> }
struct Packet { code: u8, value: Vec<u8> }
fn exchange(lock: &mut Slot, message: Vec<u8>) -> Packet {
    let prior: Vec<u8> = mem_replace(&mut lock.value, message);
    Packet { code: 5, value: prior }
}
fn drain(packet: Packet) -> Vec<u8>
    ensures result.len() == packet.value.len()
{
    let mut slot: Packet = packet;
    let empty: Vec<u8> = vec_new();
    let bytes: Vec<u8> = mem_replace(&mut slot.value, empty);
    bytes
}
fn give_back(data: Vec<u8>) -> Result<(), Packet> {
    Err(Packet { code: 2, value: data })
}
fn main() uses alloc, io, thread {
    let mut first: Vec<u8> = vec_new();
    let reserved: bool = vec_try_reserve(&mut first, 1);
    if reserved { vec_push(&mut first, 43); }
    let initial: Slot = Slot { value: first };
    let created: Option<Shared<Mutex<Slot>>> = shared_try_new(Mutex::new(initial));
    match created {
        Some(cell) => {
            let incoming: Vec<u8> = vec_new();
            let received: Packet = cell.with_lock(move |g: &mut Slot| exchange(&mut g, incoming));
            let answer: Vec<u8> = drain(received);
            let refused: Result<(), Packet> = give_back(answer);
            match refused {
                Ok(_) => print_uint(99),
                Err(e) => { print_uint(e.code as u64); print_uint(e.value[0] as u64); }
            }
        }
        None => print_uint(0),
    }
}
MKT
cat > "$tmp/linear" <<'MKT'
struct Reason { code: u8 }
#[linear]
struct Endpoint { id: u64 }
fn create(n: u64) -> Result<Endpoint, Reason> {
    if n == 0 { return Err(Reason { code: 2 }); }
    Ok(Endpoint { id: n })
}
fn finish(item: Endpoint) -> u64 {
    let Endpoint { id } = item;
    id
}
fn main() uses io {
    let pending: Result<Endpoint, Reason> = create(7);
    match pending {
        Ok(handle) => {
            let consumed: u64 = finish(handle);
            print_uint(consumed);
        }
        Err(_) => print_uint(99),
    }
}
MKT
cat > "$tmp/fresh" <<'MKT'
enum Reject { Empty, Later }
enum Wrong { Empty, Later }
fn fresh(n: usize) -> Option<Vec<u8>> uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    if n == 0 { return None; }
    let ok = vec_try_reserve(&mut bytes, 1);
    if !ok { return None; }
    vec_push(&mut bytes, 41);
    Some(bytes)
}
fn decide(n: usize) -> Result<usize, Reject> {
    if n > 1 { return Err(Reject::Later); }
    Ok(n)
}
fn get(n: usize) -> Result<Vec<u8>, Reject> uses alloc {
    let mut out = match fresh(n) {
        Some(v) => v,
        None => { return Err(Reject::Empty); }
    };
    out[0] += 1;
    let next = decide(n);
    match next {
        Ok(size) => Ok(out),
        Err(e) => Err(e),
    }
}
fn forward(n: usize) -> Result<Vec<u8>, Reject> uses alloc {
    let prefix = get(1)?;
    let next = get(n)?;
    assert prefix.len() == next.len();
    Ok(next)
}
fn main() uses alloc, io {
    let first: Result<Vec<u8>, Reject> = forward(0);
    match first {
        Ok(_) => print_uint(99),
        Err(e) => { assert e == Reject::Empty; print_uint(1); }
    }
    let second: Result<Vec<u8>, Reject> = forward(1);
    match second {
        Ok(bytes) => { assert bytes.len() == 1; print_uint(bytes[0] as u64); },
        Err(_) => print_uint(99),
    }
    let third: Result<Vec<u8>, Reject> = forward(2);
    match third {
        Ok(_) => print_uint(99),
        Err(e) => { assert e == Reject::Later; print_uint(2); }
    }
}
MKT
for compiler in "$regular" "$checked"; do
    for input in bytes linear fresh; do
        "$compiler" < "$tmp/$input" > "$tmp/client.c" || fail "compile $input"
        link
        out=$("$tmp/program") || fail "cleanup $input"
        if [ "$input" = bytes ]; then
            [ "$out" = 243 ] || fail "vector field transfer"
        elif [ "$input" = fresh ]; then
            [ "$out" = 1422 ] || fail "fresh option transfer"
        else
            [ "$out" = 7 ] || fail "linear call"
        fi
    done
done
rejects=0
reject() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad"; then fail "no match $2"; fi
    for compiler in "$regular" "$checked"; do
        if "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error"; then fail "missed refusal $2"; fi
    done
    rejects=$((rejects + 1))
}

reject fresh 's/Some(v) => v,/Some(v) => vec_new(),/'
reject fresh 's/Some(v) => v,/Some(v) => v, Some(w) => w,/'
reject fresh 's/Some(v) => v,/Some(v) => other,/'
reject fresh 's/Some(v) => v,/Some(_) => v,/'
reject fresh 's/Some(v) => v,/Some(v) => { v },/'
reject fresh 's/None => { return Err(Reject::Empty); }/None => { }/'
reject fresh 's/match fresh(n)/match fresh(n) + 1/'
reject fresh 's/match fresh(n)/match fresh(false)/'
reject fresh 's/match fresh(n)/match fresh(n, n)/'
reject fresh 's/let mut out =/let mut out: Vec<u64> =/'
reject fresh 's/Ok(out)/Ok(n)/'
reject fresh 's/let prefix = get(1)?/let prefix: Vec<u64> = get(1)?/'
reject fresh 's/let next = get(n)?/let next = get(n)??/'
reject fresh 's/let next = get(n)?/let next = get(false)?/'
reject fresh 's/let next = get(n)?/let next = prefix?/'
reject fresh 's/let prefix = get(1)?/let prefix = get(1)? + 1/'
reject fresh 's/Ok(out)/Ok(v)/'
reject fresh 's/Err(Reject::Empty)/Err(Wrong::Empty)/'
reject fresh 's/let first:/let mut first:/'
reject fresh 's/let second: Result<Vec<u8>, Reject>/let second: Result<Vec<u8>, Wrong>/'
reject fresh 's/assert bytes.len()/bytes[0] = 0; assert bytes.len()/'
reject fresh 's/let third:/let alias = second; let third:/'
reject linear 's/let pending:/let mut pending:/'
reject linear 's/match pending {/return; match pending {/'
reject linear 's/match pending {/let alias = pending; match pending {/'
reject linear 's/match pending {/if true { match pending {/; s/Err(_) => print_uint(99),/Err(_) => print_uint(99), }/'
reject linear 's/Ok(handle)/Ok(_)/;s/finish(handle)/3/'
reject linear 's/finish(handle)/3/'
reject linear 's/let consumed:/return; let consumed:/'
reject linear 's/let consumed:/if true { let value: u64 = finish(handle); } let consumed:/'
reject linear 's/let consumed:/let early: u64 = finish(handle); let consumed:/'
reject linear 's/print_uint(consumed);/print_uint(consumed); let again: u64 = finish(handle);/'
reject linear 's/print_uint(consumed);/print_uint(consumed); let copy = handle;/'
reject linear 's/print_uint(consumed);/print_uint(consumed); print_uint(handle.id);/'
reject linear 's/let consumed:/let alias = handle; let consumed:/'
reject linear 's/finish(handle)/finish(\&handle)/'
reject linear 's/let Endpoint { id } = item;/let id: u64 = 0;/'
reject linear 's/let pending: Result<Endpoint, Reason> = create(7);/let pending: Result<Endpoint, Reason> = create(7); let other: Result<Endpoint, Reason> = create(8);/'
reject linear 's/match pending {/match pending { Ok(p) => { let done = finish(p); } Err(_) => {} } match pending {/'
reject bytes 's/Slot { value: first };/Slot { value: first }; print_uint(first.len() as u64);/'
reject bytes 's/let mut slot:/let slot:/'
reject bytes 's/let empty:/let stolen = packet; let empty:/'
reject bytes 's/let empty:/print_uint(packet.code as u64); let empty:/'
reject bytes 's/mem_replace(\&mut slot.value, empty)/mem_replace(\&mut slot.code, empty)/'
reject bytes 's/mem_replace(\&mut lock.value, message)/mem_replace(\&lock.value, message)/'
reject bytes 's/let answer:/print_uint(incoming.len() as u64); let answer:/'
reject bytes 's/let refused:/print_uint(received.code as u64); let refused:/'
reject bytes 's/let refused:/let mut refused:/'
reject bytes 's/match refused {/print_uint(answer.len() as u64); match refused {/'
reject bytes 's/match refused {/let copy = refused; match refused {/'
reject bytes 's/print_uint(e.code as u64);/let copy: Vec<u8> = e.value; print_uint(e.code as u64);/'
reject bytes 's/print_uint(e.code as u64);/e.code = 4; print_uint(e.code as u64);/'
reject bytes 's/with_lock(move |/with_lock(|/'
reject bytes 's/exchange(\&mut g, incoming)/exchange(\&mut g, \&incoming)/'
reject bytes 's/exchange(\&mut g, incoming)/exchange(\&mut g, incoming, incoming)/'
reject bytes 's/exchange(\&mut g, incoming)/exchange(\&mut g, vec_new())/'
reject bytes 's/let prior:/let parked: i64 = task_park(1); let prior:/;s/message: Vec<u8>) -> Packet {/message: Vec<u8>) -> Packet uses thread {/'
reject bytes 's/uses alloc, io, thread/uses alloc, io/'
reject bytes 's/Result<(), Packet>/Result<Vec<u8>, Packet>/g'
reject bytes 's/Result<(), Packet>/Result<(), Slot>/g'
reject bytes 's/let bytes: Vec<u8> = mem_replace(\&mut slot.value, empty);/let bytes: Vec<u8> = mem_replace(\&mut slot.value, empty); let reused: usize = empty.len();/'
sed 's/result.len() == packet.value.len()/result.len() != packet.value.len()/' "$tmp/bytes" > "$tmp/false"
"$checked" < "$tmp/false" > "$tmp/client.c" || fail "compile negative contract"
link
rc=0
"$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
[ "$rc" -eq 101 ] || fail "missed consumed record contract"
echo "Owned outcomes passed both modes, a changed contract and $rejects refusal cases."

