#!/bin/sh
# Transfer byte owners across a request and restore a field on disjoint paths.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-message.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Message transfer failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
#[derive(Copy)]
struct ResultInfo { bytes: usize, good: bool }
struct Endpoint { open: bool }
struct Reply { body: Vec<u8>, detail: Vec<u8> }
fn deliver(cell: &Endpoint, path: &[u8], token: &[u8], timed: bool, msg: Vec<u8>, limit: usize, reply: &mut Reply) -> ResultInfo uses alloc {
    if !cell.open || timed || path.len() == 0 || token.len() == 0 || msg.len() > limit {
        return ResultInfo { bytes: 0, good: false };
    }
    let size: usize = msg.len();
    let prior: Vec<u8> = mem_replace(&mut reply.body, msg);
    ResultInfo { bytes: size, good: true }
}
fn forward(cell: &Endpoint, path: &[u8], token: &[u8], timed: bool, msg: Vec<u8>, limit: usize, reply: &mut Reply) -> ResultInfo uses alloc {
    deliver(&cell, &path, &token, timed, msg, limit, &mut reply)
}
fn cycle(reply: &mut Reply, early: bool) -> bool uses alloc {
    let mut i: usize = 0;
    while i < 3
        decreases 3 - i
    {
        let fields: Vec<u8> = mem_replace(&mut reply.body, vec_new());
        if fields.len() != 1 || early {
            let back: Vec<u8> = mem_replace(&mut reply.body, fields);
            return false;
        }
        let back: Vec<u8> = mem_replace(&mut reply.body, fields);
        i += 1;
    }
    let fields: Vec<u8> = mem_replace(&mut reply.detail, vec_new());
    let back: Vec<u8> = mem_replace(&mut reply.detail, fields);
    true
}
fn send(cell: &Endpoint, path: &[u8], token: &[u8], fail: bool, reply: &mut Reply) -> bool uses alloc {
    let mut msg: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut msg, 2);
    if !ok { return false; }
    vec_push(&mut msg, 81);
    let outcome: ResultInfo = forward(&cell, &path, &token, fail, msg, 2, &mut reply);
    outcome.good
}
fn blank(size: usize) -> Reply uses alloc {
    assert size == 2;
    Reply { body: vec_new(), detail: vec_new() }
}
fn reset(reply: &mut Reply) -> usize uses alloc {
    let saved: Reply = mem_replace(&mut reply, blank(2));
    assert reply.body.len() == 0;
    saved.body.len()
}
fn main() uses alloc, io {
    let endpoint: Endpoint = Endpoint { open: true };
    let mut r: Reply = Reply { body: vec_new(), detail: vec_new() };
    let sent: bool = send(&endpoint, b"a", b"b", false, &mut r);
    let again: bool = send(&endpoint, b"a", b"b", false, &mut r);
    let refused: bool = send(&endpoint, b"a", b"b", true, &mut r);
    let first: bool = cycle(&mut r, true);
    let second: bool = cycle(&mut r, false);
    if !sent || !again {
        assert sent || again;
        print_uint(4);
        return;
    }
    assert !refused && !first && second;
    assert r.body.len() == 1 && r.body[0] == 81;
    let size: usize = reset(&mut r);
    assert size == 1 && r.body.len() == 0;
    print_uint(1);
}
MKT
cat > "$tmp/monitor.c" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdlib.h>
static int live, attempt, fail_at;
static void *track(void *p) { live += !!p; return p; }
static void *resize(void *p,size_t n) {
    if (++attempt == fail_at) return NULL;
    if (!p) return track(realloc(NULL,n));
    if (!n) abort();
    return realloc(p,n);
}
static void drop(void *p) { if (p) --live; free(p); }
#define malloc(n) track(malloc(n))
#define calloc(n,w) track(calloc(n,w))
#define realloc(p,n) resize(p,n)
#define free(p) drop(p)
#define main client_main
#include "generated.c"
#undef main
int main(int argc,char **argv) {
    fail_at=atoi(argv[1]);
    int rc=client_main(argc,argv);
    zfinish();
    return live || attempt != 3 ? 42 : rc;
}
C
reject() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then fail "no change $1"; fi
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/output" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
    count=$((count+1))
}
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    for n in 0 1 2 3; do
        expected=4
        case $n in 0|3) expected=1;; esac
        "$tmp/run" "$n" > "$tmp/out" || fail "cleanup $n"
        [ "$(cat "$tmp/out")" = "$expected" ] || fail "result $n"
    done
    count=0
    reject 's/blank(2)/blank(reply.body.len())/'
    reject 's/blank(2)/blank(false)/'
    reject 's/blank(2)/reply/'
    reject 's/blank(2)/ResultInfo { bytes: 1, good: true }/'
    reject 's/\&mut reply, blank(2)/\&reply, blank(2)/'
    reject 's/let saved: Reply/let saved: Endpoint/'
    reject 's/let prior: Vec<u8> =/let prior: Vec<u64> =/'
    reject 's/reply.body, msg);/reply.body, msg); assert msg.len() == 0;/'
    reject 's/reply.body, msg);/reply.body, msg); let other: Vec<u8> = mem_replace(\&mut reply.detail, msg);/'
    reject 's/reply.body, msg)/reply.body, reply.detail)/'
    reject 's/reply.body, msg)/reply.missing, msg)/'
    reject 's/\&mut reply.body, msg/\&reply.body, msg/'
    reject 's/\&mut Reply/\&Reply/g'
    reject 's/body, vec_new()/body, vec_new(1)/'
    reject 's/return false;$/return fields.len() == 0;/'
    reject 's/        i += 1;/        assert fields.len() == 0; i += 1;/'
    reject 's/    while i/    let outer: Vec<u8> = vec_new(); while i/;s/reply.body, fields/reply.body, outer/g'
    reject 's/return false;$/i += 1;/'
    reject 's/    outcome.good/    assert msg.len() == 0; outcome.good/'
    reject 's/\&path, \&token, fail/\&msg, \&token, fail/'
    reject 's/\&path, \&token, fail/\&reply.body, \&token, fail/'
    reject 's/msg, 2, \&mut reply/msg, msg.len(), \&mut reply/'
    reject 's/msg, 2, \&mut reply/msg, 2, \&reply/'
    reject 's/msg, 2, \&mut reply/msg, 2, \&mut cell/'
    reject 's/limit: usize, reply/limit: Vec<u8>, reply/'
done
echo "Message transfer, three reserve failures and $count refusals passed."
