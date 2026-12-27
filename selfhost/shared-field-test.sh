#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-gates.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Mutex records failed ($1)" >&2; exit 1; }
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
cat > "$tmp/holder" <<'MKT'
struct Holder { cell: Option<Shared<Mutex<Counter>>>, serial: u64 }
struct Counter { value: u64 }
fn make(cell: &Shared<Mutex<Counter>>) -> Holder {
    Holder { cell: Some(shared_clone(&cell)), serial: 72 }
}
fn read(h: &Holder) -> u64 uses thread {
    match h.cell {
        Some(x) => {
            let value: u64 = x.with_lock(|c: &mut Counter| c.value);
            return value;
        },
        None => { return 0; }
    }
}
fn inc(c: &mut Counter) { c.value += 1; }
fn main() uses alloc, thread {
    let empty: Holder = Holder { cell: None, serial: 1 };
    let zero: u64 = read(&empty);
    assert zero == 0;
    let made: Option<Shared<Mutex<Counter>>> = shared_try_new(Mutex::new(Counter { value: 31 }));
    match made {
        Some(cell) => {
            let holder: Holder = make(&cell);
            let shadow: Holder = Holder { cell: Some(shared_clone(&cell)), serial: 0 };
            match holder.cell {
                Some(other) => { other.with_lock(|c: &mut Counter| inc(&mut c)); },
                None => { assert false; }
            }
            let value: u64 = read(&shadow);
            assert value == 32;
        },
        None => { assert false; }
    }
}
MKT
cat > "$tmp/linear" <<'MKT'
struct State { value: u64 }
#[linear]
struct Owner { cell: Option<Shared<Mutex<State>>> }
fn build(cell: &Shared<Mutex<State>>) -> Result<Owner, i64> {
    Ok(Owner { cell: Some(shared_clone(&cell)) })
}
fn consume(owner: Owner) -> u64 uses thread {
    let Owner { cell } = owner;
    match cell {
        Some(c) => {
            let n: u64 = c.with_lock(|v: &mut State| v.value);
            return n;
        }
        None => { return 0; }
    }
}
fn call(cell: &Shared<Mutex<State>>) -> u64 uses thread {
    let o: Owner = match build(&cell) {
        Ok(owner) => owner,
        Err(_) => { return 0; }
    };
    let out: u64 = consume(o); return out;
}
fn main() uses alloc, thread {
    let made: Option<Shared<Mutex<State>>> = shared_try_new(Mutex::new(State { value: 4 }));
    match made {
        Some(cell) => {
            let read: u64 = call(&cell);
            assert read == 4;
        }
        None => { assert false; }
    }
}
MKT
cat > "$tmp/buffer" <<'MKT'
use std::task;
struct Queue { data: Vec<u8>, tickets: Vec<u64>, total: usize }
struct Handle { cell: Option<Shared<Mutex<Queue>>> }
fn fresh() -> Queue uses alloc {
    let mut data: Vec<u8> = vec_new();
    let mut tickets: Vec<u64> = vec_new();
    let bytes = vec_try_reserve(&mut data, 1);
    let words = vec_try_reserve(&mut tickets, 1);
    assert bytes && words;
    Queue { data: data, tickets: tickets, total: 0 }
}
fn enqueue(q: &mut Queue, b: u8) -> usize uses alloc {
    let bytes = vec_try_reserve(&mut q.data, 1);
    let words = vec_try_reserve(&mut q.tickets, 1);
    if bytes && words {
        vec_push(&mut q.data, b);
        vec_push(&mut q.tickets, q.total as u64);
        q.total += 1;
    }
    return q.total;
}
fn worker(cell: &Shared<Mutex<Queue>>, n: usize) -> usize uses thread, alloc {
    let mut remaining = n;
    while remaining > 0
        decreases remaining
    {
        let len: usize = cell.with_lock(|q: &mut Queue| enqueue(&mut q, 11));
        remaining -= 1;
    }
    return n;
}
fn main() uses alloc, thread, io {
    let local: Queue = fresh();
    let inline: Mutex<Queue> = Mutex::new(local);
    let len: usize = inline.with_lock(|q: &mut Queue| enqueue(&mut q, 7));
    assert len == 1;
    let state: Queue = fresh();
    let made: Option<Shared<Mutex<Queue>>> = shared_try_new(Mutex::new(state));
    match made {
        Some(cell) => {
            let owner: Handle = Handle { cell: Some(shared_clone(&cell)) };
            let clone: Shared<Mutex<Queue>> = shared_clone(&cell);
            match task::spawn(move || worker(&clone, 1024)) {
                Ok(t) => {
                    let parent = worker(&cell, 1024);
                    let child: usize = task_join(t);
                    assert parent == child;
                }
                Err(_) => { assert false; }
            }
            match owner.cell {
                Some(h) => {
                    let total: usize = h.with_lock(|x: &mut Queue| x.total);
                    assert total == 2048;
                    print_uint(total as u64);
                }
                None => { assert false; }
            }
        }
        None => { print_uint(1); }
    }
}
MKT
for compiler in "$regular" "$checked"; do
    for client in holder linear buffer; do
        "$compiler" < "$tmp/$client" > "$tmp/client.c" || fail "compile $client"
        link
        value=$("$tmp/program") || fail "cleanup $client"
        if [ "$client" = buffer ]; then
            [ "$value" = 2048 ] || fail counter
            link -DFAIL_CELL
            value=$("$tmp/program") || fail "allocation cleanup"
            [ "$value" = 1 ] || fail "allocation failure"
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

reject holder 's/^struct Holder/#[derive(Copy)] struct Holder/'
reject holder 's/struct Holder { cell: Option<Shared<Mutex<Counter>>>/struct Holder { cell: Shared<Mutex<Counter>>/'
reject holder 's/struct Holder { cell: Option<Shared<Mutex<Counter>>>/struct Holder { cell: \&Shared<Mutex<Counter>>/'
reject holder 's/struct Holder { cell: Option<Shared<Mutex<Counter>>>/struct Holder { cell: Mutex<Counter>/'
reject holder 's/Some(shared_clone(\&cell))/Some(cell)/'
reject holder 's/Some(shared_clone(\&cell))/Some(\&cell)/'
reject holder 's/shared_clone(\&cell)/shared_clone(cell)/'
reject holder 's/shared_clone(\&cell)/shared_clone(\&mut cell)/'
reject holder 's/shared_clone(\&cell)/shared_clone(\&unknown)/'
reject holder 's/shared_clone(\&cell)/shared_clone(\&cell, \&cell)/'
reject holder 's/Some(shared_clone(\&cell))/shared_clone(\&cell)/'
reject holder 's/let shadow:/let stolen = holder.cell; let shadow:/'
reject holder 's/let shadow:/let copy = holder; let shadow:/'
reject holder 's/let shadow:/let alias: Holder = holder; let shadow:/'
reject holder 's/let shadow:/let _ = Holder { cell: Some(shared_clone(\&cell)), serial: 0 }; let shadow:/'
reject holder 's/let shadow:/let wrong: Holder = Holder { cell: holder.cell, serial: 0 }; let shadow:/'
reject holder 's/match holder.cell/match holder.unknown/'
reject holder 's/other.with_lock/let second: u64 = read(\&holder); other.with_lock/'
reject holder 's/let holder:/let mut holder:/;s/let shadow:/holder.cell = None; let shadow:/'
reject holder 's/let value: u64 = read(\&shadow);/let value: u64 = read(\&other);/'
reject holder 's/struct Holder/struct Other { value: u64 } struct Holder/;s/struct Holder { cell: Option<Shared<Mutex<Counter>>>/struct Holder { cell: Option<Shared<Mutex<Other>>>/'
reject linear 's/let Owner { cell } = owner;/let Owner { cell } = owner; let again = owner;/'
reject linear 's/let Owner { cell } = owner;/let Owner { wrong } = owner;/'
reject linear 's/let out: u64 = consume(o);/let out: u64 = 1;/'
reject linear 's/let out: u64 = consume(o);/let out: u64 = consume(o); let also: u64 = consume(o);/'
reject buffer 's/struct Queue/#[derive(Copy)] struct Queue/'
reject buffer 's/struct Queue/#[linear] struct Queue/'
reject buffer 's/data: Vec<u8>/data: Vec<u32>/'
reject buffer 's/tickets: Vec<u64>/tickets: Vec<usize>/'
reject buffer 's/tickets: Vec<u64>/tickets: Vec<Vec<u64>>/'
reject buffer 's/Mutex::new(state)/Mutex::new(\&state)/'
reject buffer 's/Mutex::new(local)/Mutex::new(\&mut local)/'
reject buffer 's/let len: usize = inline/let again: Mutex<Queue> = Mutex::new(local); let len: usize = inline/'
reject buffer 's/match made/let duplicate: Mutex<Queue> = Mutex::new(state); match made/'
reject buffer 's/let state: Queue = fresh();/let state: Queue = fresh(); let copy = state;/'
reject buffer 's/let total: usize = h.with_lock(|x: \&mut Queue| x.total);/let total: usize = h.with_lock(|x: \&mut Queue| x.tickets);/'
reject buffer 's/n: usize) -> usize uses thread, alloc/n: usize) -> usize uses thread/'
reject buffer 's/uses thread, alloc/uses thread, io/'
reject buffer 's/^fn enqueue/partial fn enqueue/'
reject buffer 's/^fn enqueue/fn other() {} fn enqueue/;s/^    let bytes = vec_try_reserve(\&mut q/    other(); let bytes = vec_try_reserve(\&mut q/'
echo "Shared fields and vector payloads passed both modes, heap accounting, launch and allocation cases, and $rejects compiler refusals."

