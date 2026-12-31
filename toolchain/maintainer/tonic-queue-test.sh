#!/bin/sh
# Exercise the pinned Tonic queue independently of the socket transport.
# The private pool helpers retain their original bodies and signatures.
set -eu
regular=$1
checked=$2
src=$3/tonic/src
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tonic.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Tonic queue failed ($1)" >&2; exit 1; }
{
cat <<'MKT'
mod tn_status;
mod tn_call;
mod tn_pool;
fn main() uses alloc {
    tn_pool::exercise();
}
#file tn_status
MKT
sed -n '22,36p' "$src/tn_status.mkt"
cat <<'MKT'
#file tn_call
MKT
sed -n '3,8p' "$src/tn_call.mkt"
cat <<'MKT'
#file tn_pool
use tn_call::failure;
use tn_call::KIND_LOCAL;
MKT
sed -n '21,45p;1028,1304p' "$src/tn_pool.mkt"
cat <<'MKT'
pub fn exercise() uses alloc {
    let mut jobs: Vec<Job> = vec_new();
    let ok: bool = vec_try_reserve(&mut jobs, 2);
    assert ok;
    let mut i: usize = 0;
    while i < 2
        invariant i <= 2
        decreases 2 - i
    {
        assert jobs.len() < vec_capacity(&jobs);
        vec_push(&mut jobs, empty_job());
        i = i + 1;
    }
    let mut b: Board = Board { jobs: jobs, next_seq: 0, idle: vec_new(), line: vec_new(), closed: false, workers: 0 };
    let first = reserve(&mut b, 101);
    let second = reserve(&mut b, 102);
    assert first.code == GOT && first.slot == 0;
    assert second.code == GOT && second.slot == 1;
    assert b.jobs[0].state == RESERVED;
    assert b.jobs[1].caller == 102;
    let waiting = reserve(&mut b, 103);
    let repeat = reserve(&mut b, 103);
    let later = reserve(&mut b, 104);
    assert waiting.code == FULL && repeat.code == FULL && later.code == FULL;
    assert b.line.len() == 2;
    let left = leave_line(&mut b, 103);
    assert left.wake && left.caller == 104;
    let mut discard: Vec<u8> = vec_new();
    if vec_try_reserve(&mut discard, 1) { vec_push(&mut discard, 22); }
    let abandoned = Work { path: discard, token: vec_new(), msg: vec_new(), timed: false, max_recv: 0, deadline: 0 };
    let refused = fill(&mut b, 0, 102, abandoned);
    assert refused.code == SHUT;
    assert b.jobs[0].state == RESERVED;
    let mut path: Vec<u8> = vec_new();
    if vec_try_reserve(&mut path, 1) { vec_push(&mut path, 47); }
    let outgoing: Work = Work { path: path, token: vec_new(), msg: vec_new(), timed: true, max_recv: 0, deadline: 1 };
    let sent = fill(&mut b, 0, 101, outgoing);
    assert sent.code == GOT;
    assert b.jobs[0].state == QUEUED;
    let later_job = fill(&mut b, 1, 102, no_work());
    assert later_job.code == GOT;
    let running = take_job(&mut b, 201);
    assert running.code == GOT && running.slot == 0;
    assert b.jobs[0].state == RUNNING;
    assert running.work.timed;
    let waiting_job = collect(&mut b, 0, LOOK);
    assert waiting_job.code == WAITING;
    let mut body: Vec<u8> = vec_new();
    if vec_try_reserve(&mut body, 1) { vec_push(&mut body, 90); }
    let reply: Done = Done { outcome: failure(KIND_LOCAL, tn_status::INTERNAL, false), body: body, message: vec_new(), details: vec_new() };
    let finished = finish_job(&mut b, 0, reply);
    assert finished.caller == 101 && finished.wake;
    let answer = collect(&mut b, 0, LOOK);
    assert answer.code == GOT && answer.caller == 104;
    assert answer.done.outcome.code == 13;
    let removed = collect(&mut b, 1, UNQUEUE);
    assert removed.code == GAVE_UP_QUEUED;
    assert b.jobs[0].state == FREE && b.jobs[1].state == FREE;
    b.closed = true;
    let closed = reserve(&mut b, 105);
    assert closed.code == SHUT;
}
#spec tn_status
MKT
sed -n '20p;44,58p;165,170p' "$src/tn_status.spec.mkt"
echo '#spec tn_call'
sed -n '38p;50p;60,78p;125,139p' "$src/tn_call.spec.mkt"
echo '#spec tn_pool'
sed -n '36p;48,83p' "$src/tn_pool.spec.mkt"
echo 'pub fn exercise() uses alloc;'
} > "$tmp/input"
[ "$(grep -c '^fn ' "$tmp/input")" -eq 13 ] || fail 'helper count'
[ "$(grep -c '^example ' "$tmp/input")" -eq 5 ] || fail 'examples'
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
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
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
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    build
    "$tmp/run"
    build -DMAKOTO_TEST
    "$tmp/run"
    count=0
    reject 's/jobs: Vec<Job>/jobs: Vec<Work>/'
    reject 's/let prev: Job/let prev: Done/'
    reject 's/let mut j: Job = prior;/let mut j: Job = prior; assert prior.state == 0;/'
    reject 's/let mut j: Job = prior;/let j: Job = prior;/'
    reject 's/return Submitted { code: GOT, slot: i/let dup = job.state; return Submitted { code: GOT, slot: i/'
    reject 's/let mut best: usize/let copied: Job = b.jobs[0]; let mut best: usize/'
    reject 's/, 101, outgoing)/, 101, no_done())/'
    reject 's/assert sent.code/assert outgoing.timed; assert sent.code/'
    reject 's/assert refused.code/assert abandoned.timed; assert refused.code/'
    reject 's/assert finished.caller/assert reply.outcome.ok; assert finished.caller/'
    reject 's/mem_replace(\&mut j.work, no_work())/mem_replace(\&mut j.work, no_done())/'
    reject 's/let reply: Done/let reply: Work/'
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/generated.c")" -eq 5 ] || fail 'example coverage'
echo "Tonic queue passed 12 original helpers, five checked examples and $count refusals in both modes."
