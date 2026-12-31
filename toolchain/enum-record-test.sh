#!/bin/sh
# A tagged record can be borrowed in an arm, dropped or moved on exit.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-enum-record.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Record enum failed ($1)" >&2; exit 1; }

cat > "$tmp/input" <<'MKT'
struct Data { bytes: Vec<u8>, code: usize }
enum Step { Got(Data), Again, Stop }
fn read_next(n: usize) -> Step uses alloc {
    if n == 0 { return Step::Stop; }
    if n == 1 { return Step::Again; }
    let mut input: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut input, 1) { return Step::Stop; }
    vec_push(&mut input, 71);
    let d: Data = Data { bytes: input, code: n };
    Step::Got(d)
}
fn relay(n: usize) -> Option<Data> uses alloc {
    let mut rounds: usize = 0;
    while rounds < 2 {
        rounds += 1;
        let step: Step = read_next(n);
        match step {
            Step::Got(d) => { return Some(d); }
            Step::Again => {}
            Step::Stop => { return None; }
        }
    }
    None
}
fn status(n: usize) -> usize uses alloc {
    let event = read_next(n);
    match event {
        Step::Stop => { return 0; }
        Step::Got(item) => { return item.code; }
        Step::Again => { return 1; }
    }
}
fn discard() uses alloc {
    let ignored = read_next(7);
    let other = read_next(2);
    match other {
        Step::Again => {}
        Step::Stop => {}
        Step::Got(_) => {}
    }
}
fn main() uses alloc {
    discard();
    assert status(0) == 0;
    assert status(1) == 1;
    assert status(4) == 4;
    let answer = relay(3);
    match answer {
        Some(value) => { assert value.code == 3; assert value.bytes[0] == 71; }
        None => { assert false; }
    }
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
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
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
    count=0
    reject 's/enum Step/#[derive(Copy)] enum Step/'
    reject 's/enum Step/#[linear] enum Step/'
    reject 's/Got(Data)/Got(Step)/'
    reject 's/Got(Data)/Got(usize)/'
    reject 's/Got(Data)/Got(Missing)/'
    reject 's/Got(Data)/Got(Data, Data)/'
    reject 's/Got(Data)/Got(Data), More(Data)/'
    reject 's/Got(Data)/Got(Data), Stop/'
    reject 's/-> Step uses alloc/-> Step/'
    reject 's/^    Step::Got(d)/    Step::Missing(d)/'
    reject 's/^    Step::Got(d)/    Step::Got(n)/'
    reject 's/^    Step::Got(d)/    Step::Got/'
    reject 's/^    Step::Got(d)/    Step::Got(d, d)/'
    reject 's/return Step::Again;/return Step::Again(n);/'
    reject 's/let step: Step/let mut step: Step/'
    reject 's/match step {/let alias: Step = step; match step {/'
    reject 's/let step: Step = read_next(n);/let step: Step = Step::Stop;/'
    reject 's/Step::Got(d) =>/Step::Got =>/'
    reject 's/Step::Got(d) =>/Step::Got(n) =>/'
    reject 's/Step::Got(d) =>/Step::Got(a,b) =>/'
    reject 's/Step::Again => {}/Step::Stop => {}/'
    reject 's/Step::Again => {}/Step::Again(extra) => {}/'
    reject 's/Step::Again => {}/Step::Again => { return Some(d); }/'
    reject 's/Step::Again => {}/Step::Again => { match step {} }/'
    reject 's/Step::Again => {}//'
    reject 's/Step::Again => {}/Step::Missing => {}/'
    reject 's/return Some(d);/d.code = 8; return Some(d);/'
    reject 's/return Some(d);/let own: Data = d; return Some(own);/'
    reject 's/return Some(d);/return Some(step);/'
    reject 's/let event = read_next(n);/let event = read_next(n); let copy = event;/'
    reject 's/fn main()/fn consume(x: Step) {} fn main()/'
    reject 's/fn main()/fn consume(x: Option<Step>) {} fn main()/'
    reject 's/fn main()/fn consume(x: Result<usize, Step>) {} fn main()/'
done
echo "Record enum transfer, disposal and $count refusals passed in both builds."
