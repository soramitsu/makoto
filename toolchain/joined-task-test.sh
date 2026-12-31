#!/bin/sh
# This suite needs a POSIX thread implementation. All task bodies and
# observable results come from Makoto clients using the public API.
set -eu
regular=$1
checked=$2
driver=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-joined.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Joined task failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@" "$tmp/program.c" -o "$tmp/program"
}
build() {
    "$compiler" < "$1" > "$tmp/program.c" || fail "$1"
    link
}
expect() {
    value=$("$tmp/program") || fail "execution $1"
    [ "$value" = "$1" ] || fail "expected $1 got $value"
}
rejects=0
traps=0
reject_file() {
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error"; then fail "missed refusal $1"; fi
    done
    rejects=$((rejects + 1))
}
mutate() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad"; then fail "no match $2"; fi
}
reject() {
    mutate "$1" "$2"
    reject_file "$2"
}
trap_job() {
    mutate scalar "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ] || fail "missed trap $1"
    traps=$((traps + 1))
}

# The first two examples also run in the reference scheduler.
cat > "$tmp/shared" <<'MKT'
use std::task;
struct Counter { count: u64 }
fn add(x: &mut Counter, n: u64) -> u64 {
    if x.count <= u64::MAX - n { x.count += n; }
    return x.count;
}
fn work(cell: &Shared<Mutex<Counter>>, rounds: usize) -> u64 uses thread {
    let mut count: usize = rounds;
    while count > 0
        decreases count
    {
        let next: u64 = cell.with_lock(|x: &mut Counter| add(&mut x, 1));
        count -= 1;
    }
    return rounds as u64;
}
fn total_of(cell: &Shared<Mutex<Counter>>) -> u64 uses thread { let total: u64 = cell.with_lock(|x: &mut Counter| x.count); return total; }
fn both(cell: &Shared<Mutex<Counter>>) uses thread, alloc, io {
    let other: Shared<Mutex<Counter>> = shared_clone(&cell);
    let rounds: usize = 4000;
    match task::spawn(move || work(&other, rounds)) {
        Ok(t) => {
            let parent: u64 = work(&cell, rounds);
            let child: u64 = task_join(t);
            let total: u64 = total_of(&cell);
            print_uint(total); print_uint(parent); print_uint(child);
        },
        Err(_) => { print_uint(1); }
    }
}
fn main() uses thread, alloc, io {
    let made: Option<Shared<Mutex<Counter>>> = shared_try_new(Mutex::new(Counter { count: 0 }));
    match made {
        Some(cell) => {
            both(&cell);
        },
        None => { print_uint(0); }
    }
}
MKT
cat > "$tmp/scalar" <<'MKT'
use std::task;
fn work(x: u64) -> u64 { return x; }
fn start() {}
fn main() uses thread, alloc, io {
    let x: u64 = 41;
    let pending = task::spawn(move || work(x));
    match pending {
        Ok(t) => {
            let result_value: u64 = task_join(t);
            print_uint(result_value);
        },
        Err(_) => { print_uint(0); }
    }
    match task::spawn(move || start()) {
        Ok(other) => { task_join(other); print_uint(1); },
        Err(_) => { print_uint(0); }
    }
}
MKT
cat > "$tmp/multiple" <<'MKT'
use std::task;
struct State { value: u64 }
fn inc(s: &mut State) { s.value += 1; }
fn twice(a: &Shared<Mutex<State>>, b: &Shared<Mutex<State>>, n: i64, flag: bool) -> i64 uses thread {
    a.with_lock(|s: &mut State| inc(&mut s));
    b.with_lock(|s: &mut State| inc(&mut s));
    if flag { return n; }
    return 0;
}
fn main() uses thread, alloc, io {
    let made: Option<Shared<Mutex<State>>> = shared_try_new(Mutex::new(State { value: 0 }));
    match made {
        Some(cell) => {
            let mut rounds: usize = 32;
            while rounds > 0
                decreases rounds
            {
                let left: Shared<Mutex<State>> = shared_clone(&cell);
                let right: Shared<Mutex<State>> = shared_clone(&cell);
                let neg: i64 = -3;
                match task::spawn(move || twice(&left, &right, neg, true)) {
                    Ok(h) => {
                        let joined: i64 = task_join(h);
                        assert joined == neg;
                    }
                    Err(_) => { assert false; }
                }
                rounds -= 1;
            }
            let value: u64 = cell.with_lock(|s: &mut State| s.value);
            print_uint(value);
        },
        None => { assert false; }
    }
}
MKT

# The package driver checks capabilities before emitting any input.
app=$tmp/fixture
mkdir -p "$app/src"
cp "$tmp/shared" "$app/src/main.mkt"
cat > "$app/Kamotsu.toml" <<'TOML'
[package]
name = "joined_clients"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
thread = true
TOML
cp "$app/Kamotsu.toml" "$tmp/manifest"
for effect in thread alloc io; do
    sed "/^$effect =/d" "$tmp/manifest" > "$app/Kamotsu.toml"
    if "$driver" source "$app" > "$tmp/stream" 2> "$tmp/error"; then fail "capability $effect"; fi
    [ ! -s "$tmp/stream" ] || fail partial
done
cp "$tmp/manifest" "$app/Kamotsu.toml"
"$driver" lock "$app" > "$tmp/pin"
"$driver" locked "$app" "$tmp/pin" > "$tmp/stream"
grep -q '^use std::task;$' "$tmp/stream" || fail import
sed 's/4000/4001/' "$tmp/shared" > "$app/src/main.mkt"
if "$driver" locked "$app" "$tmp/pin" > "$tmp/drift" 2> "$tmp/error"; then fail drift; fi
[ ! -s "$tmp/drift" ] || fail partial

# Inject failures into the emitted program's existing allocation and
# pthread calls. Every allocated owner must be released on failure.
cat > "$tmp/fail.h" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdlib.h>
#include <pthread.h>
static int attempts, live;
static void verify_release(void) {
    if (live || attempts != (FAIL_AT==1 ? 1 : 2)) abort();
}
static void *try_alloc(size_t bytes) {
    if (!attempts && atexit(verify_release)) abort();
    if (++attempts == FAIL_AT) return NULL;
    void *q=malloc(bytes);
    if(q) ++live;
    return q;
}
static void drop_alloc(void *q) { if(q) --live; free(q); }
#define malloc(bytes) try_alloc(bytes)
#define free(ptr) drop_alloc(ptr)
#define pthread_create(t,a,f,arg) 1
C
for compiler in "$regular" "$checked"; do
    build "$tmp/stream"
    expect 800040004000
    expect 800040004000
    link -include "$tmp/fail.h" -DFAIL_AT=1
    expect 0
    link -include "$tmp/fail.h" -DFAIL_AT=2
    expect 1
    link -include "$tmp/fail.h" -DFAIL_AT=0
    expect 1
    build "$tmp/scalar"
    expect 411
    build "$tmp/multiple"
    expect 64
    trap_job 's/return x;/return x + u64::MAX;/'
done
compiler=$checked
trap_job 's/ -> u64 { return x;/ -> u64 requires x == 0 { return x;/'
trap_job 's/ -> u64 { return x;/ -> u64 ensures result == 0 { return x;/'

# Imports, authority, closure syntax and arity.
reject scalar '/^use std::task;/d'
reject scalar 's/std::task;/std::other;/'
reject scalar 's/use std::task;/use std::task; use std::task;/'
reject scalar 's/use std::task;/use std::task; fn task() {}/'
reject scalar 's/let x: u64/let task: u64 = 0; let x: u64/'
reject scalar 's/uses thread, alloc, io/uses alloc, io/'
reject scalar 's/uses thread, alloc, io/uses thread, io/'
reject scalar 's/uses thread, alloc, io/uses thread, alloc, io, thread/'
reject scalar 's/return x;/print_uint(x); return x;/'
reject scalar 's/ -> u64 {/ -> u64 uses io {/'
reject scalar 's/ -> u64 {/ -> u64 uses env {/'
reject scalar 's/ -> u64 {/ -> u64 uses fs {/'
reject scalar 's/ -> u64 {/ -> u64 uses rand {/'
reject scalar 's/ -> u64 {/ -> u64 uses net {/'
reject scalar 's/ -> u64 {/ -> u64 uses time {/'
reject scalar 's/move || work(x)/|| work(x)/'
reject scalar 's/move || work(x)/move |y| work(y)/'
reject scalar 's/move || work(x)/move || unknown(x)/'
reject scalar 's/move || work(x)/move || work()/'
reject scalar 's/move || work(x)/move || work(x,x)/'
reject scalar 's/move || work(x)/move || work(true)/'
reject scalar 's/move || work(x)/move || work(x) + 1/'
reject scalar 's/move || work(x)/move || work(\&x)/'
reject scalar 's/move || work(x)/move || work(x),x/'
reject scalar 's/move || work(x)/move || main()/'
reject scalar 's/move || work(x)/move || start()/'
reject scalar 's/let pending =/let work: u64 = 0; let pending =/'
reject scalar 's/let pending =/let mut pending =/'
reject scalar 's/let pending =/let _ =/'
reject scalar 's/match pending/match x/'
reject scalar 's/match pending/let escaped = pending; match pending/'
reject scalar 's/match pending/print_uint(x); match pending/'
reject scalar 's/print_uint(result_value);/let copy = pending; print_uint(result_value);/'
reject scalar 's/let x: u64 = 41;/let x: u8 = 41;/'
reject scalar 's/fn work(x: u64) -> u64 { return x; }/fn work(x: \&u64) -> u64 { return 0; }/'
reject scalar 's/fn work(x: u64) -> u64 { return x; }/fn work(x: u64) -> Option<u64> { return Some(x); }/'

# Linear success handles. The Err branch receives no handle.
reject scalar 's/Ok(t)/Ok(_)/'
reject scalar 's/Ok(t)/Ok(x)/'
reject scalar 's/Ok(t)/Ok(pending)/'
reject scalar 's/Ok(t)/Err(t)/'
reject scalar 's/Err(_)/Ok(z)/'
reject scalar 's/Err(_)/Err(t)/'
reject scalar 's/Err(_)/None/'
reject scalar 's/task_join(t)/task_join(x)/'
reject scalar 's/task_join(t)/task_join(\&t)/'
reject scalar 's/task_join(t)/task_join(t, x)/'
reject scalar 's/task_join(t)/task_join(t) + 1/'
reject scalar 's/task_join(t)/task_detach(t)/'
reject scalar 's/let result_value: u64/let result_value: usize/'
reject scalar 's/let result_value: u64/let result_value: bool/'
reject scalar 's/let result_value: u64/let result_value: i64/'
reject scalar 's/let result_value: u64/let result_value/'
reject scalar 's/let result_value: u64/let t: u64/'
reject scalar 's/let result_value:/let escaped = t; let result_value:/'
reject scalar 's/let result_value:/return; let result_value:/'
reject scalar 's/let result_value:/if x > 4 { return; } let result_value:/'
reject scalar 's/task_join(t);/task_join(t); task_join(t);/'
reject scalar 's/task_join(t);/task_join(t); let late = t;/'
reject scalar 's/task_join(t);/task_join(t); let replay: u64 = task_join(t);/'
reject scalar 's/task_join(other);//'
reject scalar 's/task_join(other);/task_detach(other);/'
reject scalar 's/task_join(other);/if true { task_join(other); }/'
reject scalar 's/task_join(other);/task_cancel(\&other); task_join(other);/'
reject scalar 's/task_join(other);/let value: u64 = task_join(other);/'
reject scalar 's/Err(_) => { print_uint(0);/Err(_) => { task_join(t); print_uint(0);/'
reject scalar 's/^fn start()/fn task_join(v: u64) -> u64 { return v; } fn start()/'
reject scalar 's/let result_value:/let task_join: u64 = 1; let result_value:/'

# Shared move captures transfer an owned clone, never a parameter loan.
reject shared 's/work(\&other, rounds)/work(other, rounds)/'
reject shared 's/work(\&other, rounds)/work(\&cell, rounds)/'
reject shared 's/work(\&other, rounds)/work(\&mut other, rounds)/'
reject shared 's/work(\&other, rounds)/work(\&other, other)/'
reject shared 's/work(\&other, rounds)/work(\&other, false)/'
reject shared 's/let parent:/let use_after = shared_clone(\&other); let parent:/'
reject shared 's/let total: u64 = total_of(\&cell);/let total: u64 = total_of(\&other);/'
reject shared 's/print_uint(1);/let after: u64 = total_of(\&other); print_uint(1);/'
reject shared '/fn both(/,/^}$/ { s/match task::spawn/if true { match task::spawn/;s/^    }$/    } }/; }'
reject shared 's/let other: Shared/let other: \&Shared/'
reject shared 's/let other: Shared/let mut other: Shared/'
reject shared 's/shared_clone(\&cell)/cell/'
reject shared 's/let child: u64/let child: usize/'
reject shared 's/uses thread, alloc, io/uses thread, io/'
reject shared 's/uses thread, alloc, io/uses alloc, io/'
reject multiple 's/twice(\&left, \&right/twice(\&left, \&left/'
reject multiple 's/twice(\&left, \&right/twice(\&cell, \&right/'
reject multiple 's/twice(\&left, \&right/twice(\&left, \&cell/'
reject multiple 's/let joined:/continue; let joined:/'
reject multiple 's/let joined:/break; let joined:/'
reject multiple 's/rounds -= 1;/let after: Shared<Mutex<State>> = shared_clone(\&right); rounds -= 1;/'
# The next two programs are well typed up to the rejected move.
cat > "$tmp/bad" <<'MKT'
use std::task;
fn take(x: u64) -> u64 { return x; }
fn borrowed(x: &u64) uses thread, alloc {
    match task::spawn(move || take(x)) {
        Ok(t) => { let joined: u64 = task_join(t); },
        Err(_) => {}
    }
}
fn main() uses thread, alloc {
    let n: u64 = 1;
    borrowed(&n);
}
MKT
reject_file 'captured scalar loan'
sed '/let left:/d;s/let mut rounds: usize/let left: Shared<Mutex<State>> = shared_clone(\&cell); let mut rounds: usize/' "$tmp/multiple" > "$tmp/bad"
reject_file 'owned capture outside repeated block'
echo "Joined tasks passed both builds, $traps runtime traps and $rejects ownership, type and effect refusals."

