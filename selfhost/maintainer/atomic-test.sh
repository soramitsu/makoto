#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-atomic.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Atomic operation failed ($1)" >&2; exit 1; }
cat > "$tmp/atoms" <<'MKT'
struct Stats {
    flag: Atomic<u8>,
    count: Atomic<u64>,
}
fn add(a: &Atomic<u64>, n: u64) -> u64 uses thread {
    let prior: u64 = atomic_fetch_add_wrap(&a, n);
    prior
}
fn inc(s: &Stats) -> u64 uses thread {
    let old_value: u64 = add(&s.count, 1u64);
    atomic_store(&s.flag, 1u8);
    old_value
}
fn main() uses thread, io {
    let state: Stats = Stats { flag: atomic_new(0u8), count: atomic_new(17u64) };
    let a: u64 = inc(&state);
    let b: u64 = atomic_load(&state.count);
    let c: u8 = atomic_swap(&state.flag, 7u8);
    let d: u8 = atomic_compare_exchange(&state.flag, 4u8, 5u8);
    let e: u8 = atomic_compare_exchange(&state.flag, 7u8, 8u8);
    let f: u8 = atomic_load(&state.flag);
    assert a == 17 && b == 18 && c == 1 && d == 7 && e == 7 && f == 8;
    let v: Atomic<u8> = atomic_new(255u8);
    let before: u8 = atomic_fetch_add_wrap(&v, 2u8);
    let after: u8 = atomic_into_inner(v);
    assert before == 255 && after == 1;
    print_uint(b);
    print_uint(f as u64);
    print_uint(after as u64);
}
MKT
cat > "$tmp/counter" <<'MKT'
use std::task;
struct Counter { count: Atomic<u64> }
fn inc(counter: &Counter) -> u64 uses thread {
    atomic_fetch_add_wrap(&counter.count, 1u64)
}
fn total(counter: &Counter) -> u64 uses thread {
    atomic_load(&counter.count)
}
fn work(cell: &Shared<Counter>, rounds: usize) -> u64 uses thread {
    let mut count: usize = rounds;
    while count > 0
        decreases count
    {
        let prior: u64 = inc(&*cell);
        count -= 1;
    }
    return rounds as u64;
}
fn both(cell: &Shared<Counter>) uses thread, alloc, io {
    let other: Shared<Counter> = shared_clone(&cell);
    let rounds: usize = 4000;
    match task::spawn(move || work(&other, rounds)) {
        Ok(t) => {
            let parent: u64 = work(&cell, rounds);
            let child: u64 = task_join(t);
            let n: u64 = total(&*cell);
            print_uint(n); print_uint(parent); print_uint(child);
        },
        Err(_) => { print_uint(1); }
    }
}
fn main() uses thread, alloc, io {
    let counter: Counter = Counter { count: atomic_new(0u64) };
    let made: Option<Shared<Counter>> = shared_try_new(counter);
    match made {
        Some(cell) => { both(&cell); },
        None => { print_uint(0); }
    }
}
MKT
exercise() {
    "$tool" < "$tmp/$1" > "$tmp/main.c" || fail "compile $1"
    expected=$2
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/main.c" -o "$tmp/program"
    value=$("$tmp/program") || fail run
    [ "$value" = "$expected" ] || fail "output $value"
}
for tool in "$regular" "$checked"; do
    exercise atoms 1881
    exercise counter 800040004000
done
refused=0
reject() {
    sed "$2" "$tmp/$1" > "$tmp/case"
    if cmp -s "$tmp/$1" "$tmp/case"; then fail "no match $2"; fi
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/case" > "$tmp/main.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "accepted $2"
    done
    refused=$((refused+1))
}
reject atoms 's/uses thread, io/uses io/'
reject atoms 's/uses thread {/uses io {/'
reject atoms 's/struct Stats/#[derive(Copy)] struct Stats/'
reject atoms 's/Atomic<u8>/Atomic<bool>/g'
reject atoms 's/Atomic<u8>/Atomic<u128>/g'
reject atoms 's/Atomic<u8>/Atomic<Vec<u8>>/g'
reject atoms 's/Atomic<u8>/Atomic<usize, u8>/g'
reject atoms 's/Atomic<u64>/Atomic<Nonexistent>/g'
reject atoms 's/\&Atomic<u64>/\&mut Atomic<u64>/'
reject atoms 's/flag: atomic_new(0u8)/flag: 0u8/'
reject atoms 's/flag: atomic_new(0u8)/flag: atomic_new(0u64)/'
reject atoms 's/flag: atomic_new(0u8)/flag: atomic_new(256)/'
reject atoms 's/atomic_new(255u8)/atomic_new(1u8, 2u8)/'
reject atoms 's/atomic_load(\&state.count)/atomic_load(state.count)/'
reject atoms 's/atomic_load(\&state.count)/atomic_load(\&mut state.count)/'
reject atoms 's/atomic_load(\&state.count)/atomic_load(\&state.flag)/'
reject atoms 's/atomic_load(\&state.count)/atomic_load(\&state.missing)/'
reject atoms 's/atomic_load(\&state.count)/atomic_load(\&state.count, 2u64)/'
reject atoms 's/atomic_load(\&state.count)/atomic_load(\&state.count.bad)/'
reject atoms 's/atomic_load(\&state.count)/state.count/'
reject atoms 's/atomic_store(\&s.flag, 1u8)/atomic_store(\&s.flag, 1u64)/'
reject atoms 's/atomic_swap(\&state.flag, 7u8)/atomic_swap(\&state.flag)/'
reject atoms 's/atomic_compare_exchange(\&state.flag, 7u8, 8u8)/atomic_compare_exchange(\&state.flag, 7u8)/'
reject atoms 's/atomic_compare_exchange(\&state.flag, 7u8, 8u8)/atomic_compare_exchange(\&state.flag, 7u8, 8u32)/'
reject atoms 's/atomic_fetch_add_wrap(\&v, 2u8)/atomic_fetch_add_wrap(\&v, 2u64)/'
reject atoms 's/let before:/let alias: Atomic<u8> = v; let before:/'
reject atoms 's/let before:/let alias = v; let before:/'
reject atoms 's/let before:/let loan: \&Atomic<u8> = \&v; let before:/'
reject atoms 's/let before:/let alias: Atomic<u8> = state.flag; let before:/'
reject atoms 's/let before:/let alias = state.flag; let before:/'
reject atoms 's/let before:/let alias = state; let before:/'
reject atoms 's/let before:/assert state == state; let before:/'
reject atoms 's/let before:/assert state.flag == state.flag; let before:/'
reject atoms 's/let before:/assert atomic_load(\&v) == 255; let before:/'
reject atoms 's/let before:/let bad = atomic_load(\&a); let before:/'
reject atoms 's/atomic_into_inner(v)/atomic_into_inner(\&v)/'
reject atoms 's/atomic_into_inner(v)/atomic_into_inner(state.flag)/'
reject atoms 's/assert before ==/let reused: u8 = atomic_load(\&v); assert before ==/'
reject atoms 's/let state: Stats/let mut state: Stats/;s/let a: u64 = inc/state.count = atomic_new(1u64); let a: u64 = inc/'
reject atoms 's/let a: u64 = inc/let bad: u64 = add(\&state.flag, 1u64); let a: u64 = inc/'
reject counter 's/uses thread {/uses alloc {/'
reject counter 's/let child:/let extra = other; let child:/'
reject counter 's/work(\&other, rounds)/work(\&cell, rounds)/'
reject counter 's/let counter: Counter/let mut counter: Counter/;s/match made {/let bad: u64 = atomic_load(\&counter.count); match made {/'
echo "Atomic loads, stores, wrapping updates, exchanges and concurrent workers passed $refused refusals."

