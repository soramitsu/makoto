#!/bin/sh
# Exercise growth, transfer to a mutex, replacement and nested cleanup.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-job-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Record vector failed ($1)" >&2; exit 1; }

cat > "$tmp/input" <<'MKT'
#[derive(Copy)]
struct Outcome { http: u32, ok: bool }
struct Done { outcome: Outcome, body: Vec<u8>, message: Vec<u8>, details: Vec<u8> }
struct Work { path: Vec<u8>, token: Vec<u8>, msg: Vec<u8>, timed: bool, max_recv: usize, deadline: u64 }
struct Job { state: u8, seq: u64, caller: u64, work: Work, done: Done }
fn no_work() -> Work uses alloc {
    Work { path: vec_new(), token: vec_new(), msg: vec_new(), timed: false, max_recv: 0, deadline: 0 }
}
fn no_done() -> Done uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    if vec_try_reserve(&mut bytes, 1) { vec_push(&mut bytes, 81); }
    Done { outcome: Outcome { http: 200, ok: true }, body: bytes, message: vec_new(), details: vec_new() }
}
fn empty_job() -> Job uses alloc {
    Job { state: 0, seq: 0, caller: 0, work: no_work(), done: no_done() }
}
struct Board { jobs: Vec<Job>, next_seq: u64 }
fn cycle(b: &mut Board, slot: usize) -> u64 uses alloc {
    if slot >= b.jobs.len() { return 99; }
    if b.jobs[slot].state != 0 { return b.jobs[slot].seq; }
    let job: Job = Job { state: 1, seq: 9, caller: 17, work: no_work(), done: no_done() };
    let prior: Job = mem_replace(&mut b.jobs[slot], job);
    let mut saved: Job = prior;
    let previous: Done = mem_replace(&mut saved.done, no_done());
    assert previous.outcome.ok;
    assert saved.state == 0;
    assert b.jobs[slot].state == 1;
    let other: Job = mem_replace(&mut b.jobs[slot], empty_job());
    assert other.done.outcome.ok;
    assert other.caller == 17;
    assert b.jobs[slot].state == 0;
    other.seq
}
fn main() uses alloc, thread {
    let mut jobs: Vec<Job> = vec_new();
    let ok: bool = vec_try_reserve(&mut jobs, 1);
    assert ok;
    let first: Job = empty_job();
    vec_push(&mut jobs, first);
    let next: bool = vec_try_reserve(&mut jobs, 1);
    assert next;
    vec_push(&mut jobs, empty_job());
    assert jobs.len() == 2;
    assert vec_capacity(&jobs) >= 2;
    let impossible = vec_try_reserve(&mut jobs, 18446744073709551615);
    assert !impossible;
    let mut board: Board = Board { jobs: jobs, next_seq: 7 };
    assert board.next_seq == 7;
    assert vec_capacity(&board.jobs) >= 2;
    assert cycle(&mut board, 1) == 9;
    assert cycle(&mut board, 2) == 99;
    let made: Option<Shared<Mutex<Board>>> = shared_try_new(Mutex::new(board));
    match made {
        Some(cell) => {
            let count: u64 = cell.with_lock(|b: &mut Board| b.next_seq);
            assert count == 7;
        }
        None => { assert false; }
    }
    let job: Job = empty_job();
    assert job.state == 0;
    assert job.done.outcome.ok;
}
MKT
cat > "$tmp/monitor.c" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdlib.h>
static int allocations;
static void *track(void *p) { allocations += !!p; return p; }
static void *resize(void *p,size_t n) {
    if (!p) return track(realloc(NULL,n));
    if (!n) abort();
    return realloc(p,n);
}
static void drop(void *p) { if (p) --allocations; free(p); }
#define malloc(n) track(malloc(n))
#define calloc(n,w) track(calloc(n,w))
#define realloc(p,n) resize(p,n)
#define free(p) drop(p)
#define main client_main
#include "generated.c"
#undef main
int main(int argc,char **argv) {
    int rc=client_main(argc,argv);
    zfinish();
    return allocations ? 42 : rc;
}
C
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/bad" "$tmp/input"; then fail "missing edit $1"; fi
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/output" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
    count=$((count+1))
}
trap_case() {
    sed "$1" "$tmp/input" > "$tmp/trap"
    if cmp -s "$tmp/input" "$tmp/trap"; then fail "missing edit $1"; fi
    "$compiler" < "$tmp/trap" > "$tmp/generated.c"
    build
    rc=0
    "$tmp/run" 2>"$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "expected a runtime check $1 ($rc)"
    grep -q 'Makoto runtime check failed' "$tmp/error" || fail "unexpected trap $1"
}
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    build
    "$tmp/run"
    trap_case 's/if b.jobs\[slot\].state/if b.jobs[2].state/'
    trap_case 's/b.jobs\[slot\], job/b.jobs[2], job/'
    trap_case 's/let next: bool = vec_try_reserve([^;]*);/let next: bool = true;/'
    count=0
    reject 's/struct Board/#[derive(Copy)] struct Board/'
    reject 's/struct Job/#[derive(Copy)] struct Job/'
    reject 's/struct Done/#[derive(Copy)] struct Done/'
    reject 's/done: Done/done: Job/'
    reject 's/jobs: Vec<Job>,/jobs: Vec<Board>,/'
    reject 's/jobs: Vec<Job>,/jobs: Vec<Work>,/'
    reject 's/jobs: Vec<Job> =/jobs: Vec<Work> =/'
    reject 's/let mut jobs/let jobs/'
    reject 's/vec_push(\&mut jobs, first)/vec_push(\&jobs, first)/'
    reject 's/vec_push(\&mut jobs, first)/vec_push(\&mut jobs, no_work())/'
    reject 's/vec_push(\&mut jobs, first)/vec_push(\&mut jobs, 7)/'
    reject 's/vec_push(\&mut jobs, first);/vec_push(\&mut jobs, first); assert first.state == 0;/'
    reject 's/let next: bool/let copy = jobs; let next: bool/'
    reject 's/let next: bool/let copy: Vec<Job> = jobs; let next: bool/'
    reject 's/let next: bool/let copy = jobs[0]; let next: bool/'
    reject 's/let next: bool/jobs[0] = empty_job(); let next: bool/'
    reject 's/jobs: jobs, next_seq/jobs: vec_new(), next_seq/'
    reject 's/assert board.next_seq/let alias: Vec<Job> = board.jobs; assert board.next_seq/'
    reject 's/assert board.next_seq/assert jobs.len() == 2; assert board.next_seq/'
    reject 's/return b.jobs\[slot\].seq/return b.jobs[slot].done/'
    reject 's/return b.jobs\[slot\].seq/return b.jobs[slot].missing/'
    reject 's/let prior: Job/let copy: Job = b.jobs[slot]; let prior: Job/'
    reject 's/let prior: Job/let prior: Work/'
    reject 's/mem_replace(\&mut b.jobs/mem_replace(\&b.jobs/'
    reject 's/mem_replace(\&mut b.jobs\[slot\], job)/mem_replace(\&mut b.jobs[slot], no_work())/'
    reject 's/mem_replace(\&mut b.jobs\[slot\], job)/mem_replace(\&mut b.jobs[slot], b.jobs[0])/'
    reject 's/let other: Job/let after = job.seq; let other: Job/'
    reject 's/let other: Job/let after = prior; let other: Job/'
    reject 's/let mut saved: Job = prior;/let mut saved: Job = prior; assert prior.state == 0;/'
    reject 's/let mut saved/let saved/'
    reject 's/saved.done, no_done()/saved.done, no_work()/'
    reject 's/saved.done, no_done()/saved.done, saved.done/'
    reject 's/let previous: Done/let previous: Work/'
    reject 's/cycle(b: \&mut Board/cycle(b: \&Board/'
    reject 's/mem_replace(\&mut b.jobs\[slot\]/mem_replace(\&mut b.jobs[true]/'
    reject 's/fn main()/fn invalid(x: Vec<Job>) {} fn main()/'
    reject 's/fn main()/fn invalid(x: \&[Job]) {} fn main()/'
    reject 's/fn main()/fn invalid(x: \&mut Vec<Job>) {} fn main()/'
    reject 's/fn main()/fn invalid() -> Vec<Job> uses alloc { vec_new() } fn main()/'
    reject 's/fn main() uses alloc, thread/fn main() uses thread/'
done
echo "Owned record vectors, growth, mutex disposal, three traps and $count refusals passed."
