#!/bin/sh
# Shared mutex subset. The POSIX harness enters emitted Makoto procedures
# concurrently and does not provide a scheduler to the language.
set -eu
regular=$1
checked=$2
driver=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-shared.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Shared mutex failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
}
build() {
    "$compiler" < "$1" > "$tmp/program.c" || fail "$1"
    link
}
# Interoperability check only. The host threads all enter the exact
# same Makoto bump function. Its clone is dropped even on an early return.
# Nothing here is linked into a Makoto build or emulates a Makoto task.
stress() {
    "$compiler" < "$tmp/locks" > "$tmp/locks.c"
    # The final count and the stress run alone cannot distinguish memory orders.
    grep -Fq 'atomic_fetch_sub_explicit(&g->count,1,memory_order_seq_cst)' "$tmp/locks.c" ||
        fail "Shared decrement ordering"
    bump=$(sed -n 's/^m_u64 \(f_[0-9][0-9]*_bump\)(.*);$/\1/p' "$tmp/locks.c")
    name=$(sed -n 's/^typedef struct {m_gate gate; m_record_[0-9][0-9]* value;} \(m_cell_[0-9][0-9]*\);$/\1/p' "$tmp/locks.c")
    [ -n "$bump" ] && [ -n "$name" ] || fail "missing entry"
    cat > "$tmp/program.c" <<'C'
#define main embedded_main
#include "locks.c"
#undef main
#include <pthread.h>
enum { THREADS = 4, RUNS = 5000 };
static void *work(void *p){
    TEST_CELL *cell = p;
    for(int i=0;i<RUNS;i++) {
        m_u64 n=TEST_BUMP(cell,1);
        check(n>0 && n<=THREADS*RUNS);
    }
    return NULL;
}
int main(void){
    TEST_CELL *cell=malloc(sizeof *cell);
    check(cell!=NULL);
    gate_init(&cell->gate);
    cell->value.field_value=0;
    pthread_t handles[THREADS];
    for(int i=0;i<THREADS;i++) check(!pthread_create(&handles[i],NULL,work,cell));
    for(int i=0;i<THREADS;i++) check(!pthread_join(handles[i],NULL));
    check(cell->value.field_value==THREADS*RUNS);
    check(atomic_load(&cell->gate.count)==1);
    check(!atomic_load(&cell->gate.held));
    gate_drop(&cell->gate);
    return 0;
}
C
    link -pthread "-DTEST_CELL=$name" "-DTEST_BUMP=$bump"
    "$tmp/program" || fail "concurrent calls"
}

rejects=0
traps=0
reject_file() {
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/bad" > "$tmp/program.c" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "accepted $1"
    done
    rejects=$((rejects + 1))
}
reject() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad"; then fail "no match $2"; fi
    reject_file "$2"
}
trap_case() {
    sed "$1" "$tmp/locks" > "$tmp/bad"
    if cmp -s "$tmp/locks" "$tmp/bad"; then fail "no match $1"; fi
    build "$tmp/bad"
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ] || fail "missed $1"
    traps=$((traps + 1))
}

cat > "$tmp/inline" <<'MKT'
struct State { value: u64 }
fn put(s: &mut State, v: u64) { s.value = v; }
fn main() uses thread {
    let m = Mutex::new(State { value: 1 });
    m.with_lock(|s: &mut State| put(&mut s, 7));
    let actual: u64 = m.with_lock(|s: &mut State| s.value);
    assert actual == 7;
}
MKT
cat > "$tmp/locks" <<'MKT'
struct Counter { value: u64 }
fn add(c: &mut Counter, n: u64) -> u64
    requires n <= u64::MAX - c.value
    ensures c.value == old(c).value + n && result == c.value
{
    c.value += n;
    c.value
}
fn inc(c: &mut Counter) { c.value += 1; }
fn bump(s: &Shared<Mutex<Counter>>, n: u64) -> u64 uses thread {
    let fork: Shared<Mutex<Counter>> = shared_clone(&s);
    let value: u64 = fork.with_lock(|v: &mut Counter| add(&mut v, n));
    if n == 1 { return value; }
    value
}
fn main() uses thread, alloc {
    let made: Option<Shared<Mutex<Counter>>> = shared_try_new(Mutex::new(Counter { value: 3 }));
    match made {
        Some(cell) => {
            let other: Shared<Mutex<Counter>> = shared_clone(&cell);
            cell.with_lock(|v: &mut Counter| inc(&mut v));
            let five: u64 = bump(&other, 1);
            assert five == 5;
            let six: u64 = bump(&cell, 1);
            assert six == 6;
            let last: u64 = other.with_lock(|s: &mut Counter| s.value);
            assert last == 6;
        }
        None => { assert false; }
    }
}
MKT

# Preserve the same source in a locked package, refuse missing capability
# grants even if all required effects appear on the private functions.
app=$tmp/fixture
mkdir -p "$app/src"
cp "$tmp/locks" "$app/src/main.mkt"
cat > "$app/Kamotsu.toml" <<'TOML'
[package]
name = "mutex_test"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
if "$driver" source "$app" > "$tmp/stream" 2> "$tmp/error"; then fail capability; fi
[ ! -s "$tmp/stream" ] || fail partial
printf '%s\n' 'thread = true' >> "$app/Kamotsu.toml"
"$driver" lock "$app" > "$tmp/pin"
"$driver" locked "$app" "$tmp/pin" > "$tmp/stream"
for compiler in "$regular" "$checked"; do
    stress
    build "$tmp/inline"
    "$tmp/program"
    build "$tmp/stream"
    "$tmp/program"

    # A failed allocation selects None without touching a payload.
    sed 's/Some(cell) => {/Some(cell) => { assert false;/;s/None => { assert false; }/None => { assert true; }/' "$tmp/locks" > "$tmp/fail"
    "$compiler" < "$tmp/fail" > "$tmp/program.c"
    cat > "$tmp/fail.h" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdlib.h>
#define malloc(bytes) ((void *)0)
C
    link -include "$tmp/fail.h"
    "$tmp/program"
    trap_case 's/value: 3/value: u64::MAX/'
done
compiler=$checked
trap_case 's/ensures c.value ==/ensures c.value !=/'
trap_case 's/requires n <=/requires n >/'

reject inline 's/uses thread//'
reject inline 's/put(s: \&mut State/put(s: \&State/'
reject inline 's/put(\&mut s/put(\&s/'
reject inline 's/put(\&mut s/put(\&mut m/'
reject inline 's/put(\&mut s, 7)/put(\&mut s, true)/'
reject inline 's/put(\&mut s, 7)/put(\&mut s)/'
reject inline 's/put(\&mut s, 7)/put(\&mut s, 7, 8)/'
reject inline 's/fn put/partial fn put/'
reject inline 's/{ s.value = v; }/{ while true {} }/'
reject inline 's/{ s.value = v; }/{ put(\&mut s, v); }/'
reject inline 's/{ s.value = v; }/uses thread { let m = Mutex::new(State { value: 1 }); m.with_lock(|x: \&mut State| put(\&mut x, 1)); }/'
reject inline 's/{ s.value = v; }/uses io { println(); s.value = v; }/;s/uses thread/uses thread, io/'
reject inline 's/{ s.value = v; }/uses net { s.value = v; }/;s/uses thread/uses thread, net/'
reject inline 's/{ s.value = v; }/uses alloc { s.value = v; }/'
reject inline 's/|s: \&mut State|/|s: \&State|/'
reject inline 's/|s: \&mut State|/|m: \&mut State|/'
reject inline 's/|s: \&mut State|/|s: \&mut Unknown|/'
reject inline 's/s.value);/s.absent);/'
reject inline 's/let actual: u64/let actual: u32/'
reject inline 's/let actual:/let extra = m; let actual:/'
reject inline 's/let actual:/let extra: Mutex<State> = m; let actual:/'
reject inline 's/let actual:/let extra: Shared<Mutex<State>> = shared_clone(\&m); let actual:/'
reject inline 's/let m =/let mut m =/'
reject inline 's/let m =/let m: Mutex<u64> =/'
reject inline 's/let m =/let m: Mutex<Unknown> =/'
reject inline 's/let actual:/let exposed = m.value; let actual:/'
reject locks 's/uses thread, alloc/uses thread/'
reject locks 's/uses thread, alloc/uses alloc/'
reject locks 's/uses thread, alloc/uses thread, alloc, thread/'
reject locks 's/ -> u64 uses thread {/ -> u64 {/'
reject locks 's/Option<Shared<Mutex<Counter>>>/Option<Shared<Counter>>/'
reject locks 's/Option<Shared<Mutex<Counter>>>/Option<Shared<Mutex<Counter>>/'
reject locks 's/Option<Shared<Mutex<Counter>>>/Option<Shared<Mutex<Counter>>>>/'
reject locks 's/shared_try_new(Mutex::new(Counter { value: 3 }))/shared_try_new(Counter { value: 3 })/'
reject locks 's/shared_clone(\&cell)/cell/'
reject locks 's/shared_clone(\&cell)/shared_clone(\&mut cell)/'
reject locks 's/shared_clone(\&cell)/shared_clone(\&made)/'
reject locks 's/shared_clone(\&cell)/shared_clone(\&other)/'
reject locks 's/let other:/let alias = made; let other:/'
reject locks 's/let other:/let alias = cell; let other:/'
reject locks 's/let five:/let alias = other; let five:/'
reject locks 's/let five:/let alias: \&Shared<Mutex<Counter>> = \&other; let five:/'
reject locks 's/let five:/let alias: \&mut Counter = \&mut other; let five:/'
reject locks 's/let five:/let alias = other.value; let five:/'
reject locks 's/bump(\&other/bump(\&made/'
reject locks 's/bump(\&other/bump(\&mut other/'
reject locks 's/bump(\&other/bump(other/'
reject locks 's/bump(s: \&Shared/bump(s: Shared/'
reject locks 's/let other: Shared/let other: \&Shared/'
reject locks 's/let other: Shared/let other: Option<Shared/'
reject locks 's/struct Counter/struct Other { value:u64 } struct Counter/;s/let other: Shared<Mutex<Counter>>/let other: Shared<Mutex<Other>>/'
reject locks 's/struct Counter/#[derive(Copy)] struct Holder { cell: Option<Shared<Mutex<Counter>>> } struct Counter/'
reject locks 's/struct Counter/#[linear] struct Counter/'
reject locks 's/{ value: u64 }/{ value: u64 } invariant |c| c.value <= 10/'
reject locks 's/let five:/let tid = task_current(1); let five:/'
reject locks 's/let five:/let h = task::spawn(move || bump(\&cell, 1)); let five:/'
echo "Shared mutexes passed $traps runtime traps and $rejects refusals."

