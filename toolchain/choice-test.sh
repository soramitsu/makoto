#!/bin/sh
# Move distinct buffers from nested Some arms into a single job.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-choice.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Nested field transfer failed ($1)" >&2; exit 1; }
cat > "$tmp/job" <<'MKT'
struct Work { path: Vec<u8>, token: Vec<u8>, msg: Vec<u8>, deadline: u64 }
#[derive(Copy)]
struct Outcome { ok: bool, code: usize }
struct Client { active: bool }
struct Reply { size: usize }
fn copied(value: &[u8]) -> Option<Vec<u8>> uses alloc {
    let mut v: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, value.len());
    if !ok { return None; }
    vec_extend_from_slice(&mut v, &value);
    Some(v)
}
fn submit(client: &Client, path: &[u8], token: &[u8], msg: Vec<u8>, deadline: u64, reply: &mut Reply) -> Outcome uses alloc {
    let p: Option<Vec<u8>> = copied(&path);
    let tk: Option<Vec<u8>> = copied(&token);
    let w: Work = match p {
        None => {
            return Outcome { ok: false, code: 1 };
        }
        Some(pv) => match tk {
            None => {
                return Outcome { ok: false, code: 2 };
            }
            Some(tv) => Work { path: pv, token: tv, msg: msg, deadline: deadline },
        },
    };
    assert w.path.len() == 1 && w.token.len() == 1 && w.msg.len() == 1;
    assert w.path[0] == 3 && w.token[0] == 5 && w.msg[0] == 7;
    reply.size = w.msg.len();
    Outcome { ok: client.active, code: 3 }
}
fn main() uses io, alloc {
    let cell = Client { active: true };
    let mut r = Reply { size: 0 };
    let path: [u8; 1] = [3];
    let token: [u8; 1] = [5];
    let out: Outcome = local_send(&cell, &path, &token, &mut r);
    print_uint(out.code as u64);
}
fn local_send(client: &Client, path: &[u8], token: &[u8], reply: &mut Reply) -> Outcome uses alloc {
    let mut msg: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut msg, 1);
    if !ok { return Outcome { ok: false, code: 0 }; }
    vec_push(&mut msg, 7);
    send(&client, &path, &token, msg, 9, &mut reply)
}
fn send(client: &Client, path: &[u8], token: &[u8], msg: Vec<u8>, deadline: u64, reply: &mut Reply) -> Outcome uses alloc {
    submit(&client, &path, &token, msg, deadline, &mut reply)
}
MKT
cat > "$tmp/payload" <<'MKT'
fn allocate(size: usize) -> Option<Vec<u8>> uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    if size == 0 { return None; }
    let ok = vec_try_reserve(&mut bytes, size);
    if !ok { return None; }
    vec_push(&mut bytes, 0);
    Some(bytes)
}
fn read(size: usize) -> bool uses alloc {
    let made: Option<Vec<u8>> = allocate(size);
    match made {
        None => false,
        Some(der) => {
            let mut buf: Vec<u8> = der;
            buf[0] = 99;
            buf.len() == 1 && buf[0] == 99
        }
    }
}
fn main() uses alloc {
    let ok = read(3);
    assert ok;
    let failed = read(0);
    assert !failed;
}
MKT
cat > "$tmp/branches" <<'MKT'
struct Issue { kind: u8, status: i64 }
#[derive(Copy)]
struct Outcome { code: u8, sent: bool }
fn failure(e: Issue, sent: bool, expired: bool) -> Outcome {
    if expired { return Outcome { code: e.kind, sent: sent }; }
    Outcome { code: 0, sent: sent }
}
fn transmit(ok: bool) -> Result<usize, Issue> {
    if ok { return Ok(1); }
    Err(Issue { kind: 8, status: -1 })
}
fn request(one: bool, two: bool) -> Result<usize, Outcome> {
    let first: Result<usize, Issue> = transmit(one);
    match first {
        Err(e) => { return Err(failure(e, false, true)); }
        Ok(_) => {}
    }
    let second: Result<usize, Issue> = transmit(two);
    match second {
        Err(e) => { return Err(failure(e, true, true)); }
        Ok(n) => { return Ok(n); }
    }
}
fn run(one: bool, two: bool) uses io {
    let out: Result<usize, Outcome> = request(one, two);
    match out {
        Err(issue) => { print_uint(issue.code as u64); print_bool(issue.sent); }
        Ok(n) => print_uint(n as u64),
    }
}
fn main() uses io {
    run(false, true);
    run(true, false);
    run(true, true);
}
MKT
cat > "$tmp/status" <<'MKT'
struct Issue { kind: u8, status: i64 }
#[derive(Copy)]
struct Outcome { code: u8, sent: bool }
fn failure(e: Issue, sent: bool, expired: bool) -> Outcome {
    if expired { return Outcome { code: e.kind, sent: sent }; }
    Outcome { code: 0, sent: sent }
}
fn transmit(ok: bool) -> Result<usize, Issue> {
    if ok { return Ok(1); }
    Err(Issue { kind: 8, status: -1 })
}
fn send(ok: bool, deadline: bool) -> Outcome {
    let wr: Result<usize, Issue> = transmit(ok);
    match wr {
        Ok(_) => {}
        Err(e) => { return failure(e, true, deadline); }
    }
    Outcome { code: 0, sent: true }
}
fn main() uses io {
    let accepted: Outcome = send(true, true);
    let refused: Outcome = send(false, true);
    let early: Outcome = send(false, false);
    assert accepted.sent && accepted.code == 0;
    assert refused.sent && refused.code == 8;
    assert early.sent && early.code == 0;
    print_uint(refused.code as u64);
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
    return live || attempt != (fail_at == 1 ? 1 : 3) ? 42 : rc;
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
    cp "$tmp/job" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    for n in 0 1 2 3; do
        expected=$((n - 1))
        if [ "$n" -eq 0 ]; then expected=3; fi
        "$tmp/run" "$n" > "$tmp/out" || fail "cleanup $n"
        [ "$(cat "$tmp/out")" = "$expected" ] || fail "result $n"
    done
    count=0
    reject 's/token: tv/token: pv/'
    reject 's/msg: msg/msg: tv/'
    reject 's/path: pv/path: path/'
    reject 's/token: tv/token: token/'
    reject 's/path: pv/path: tk/'
    reject 's/match tk/match p/'
    reject 's/    assert w.path.len()/    match tk { Some(a) => { assert false; } None => {} } assert w.path.len()/'
    reject 's/    assert w.path.len()/    match p { Some(a) => { assert false; } None => {} } assert w.path.len()/'
    reject 's/    assert w.path.len()/    assert msg.len() == 0; assert w.path.len()/'
    reject 's/    let w: Work/    let mut i: usize = 0; while i < 2 decreases 2 - i { let w: Work/;s/    reply.size = w.msg.len();/    i += 1; }/'
    reject 's/    let w: Work/    let w: Reply/'
    reject 's/Some(tv)/Some(pv)/'
    cp "$tmp/payload" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/result.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/result.c" -o "$tmp/run"
    "$tmp/run" || fail "vector payload"
    sed 's/None => false,/None => { return false; }/' "$tmp/input" > "$tmp/braced"
    "$compiler" < "$tmp/braced" > "$tmp/result.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/result.c" -o "$tmp/run"
    "$tmp/run" || fail "braced vector payload"
    reject 's/buf\[0\] = 99;/buf[0] = 99; assert der.len() == 1;/'
    reject 's/buf\[0\] = 99;/match made { Some(a) => { assert false; } None => {} } buf[0] = 99;/'
    reject 's/let mut buf: Vec<u8> = der;/let mut buf: Vec<u8> = der; let mut dup: Vec<u8> = der;/'
    cp "$tmp/branches" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/result.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/result.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/out" || fail "nested result"
    [ "$(cat "$tmp/out")" = 8false8true1 ] || fail "disjoint errors"
    reject 's/failure(e, false, true)/failure(e, false, e.kind == 8)/'
    reject 's/return Err(failure(e, false, true));/let x: Outcome = failure(e, false, true); return Err(failure(e, true, true));/'
    cp "$tmp/status" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/result.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/result.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/out" || fail "failure result"
    [ "$(cat "$tmp/out")" = 8 ] || fail "failure code"
    reject 's/true, deadline/e.kind == 8, deadline/'
    reject 's/true, deadline/true, e.kind == 8/'
    reject 's/true, deadline/true, e/'
    reject 's/return failure(e, true, deadline);/let first: Outcome = failure(e, true, deadline); return failure(e, false, deadline);/'
    reject 's/return failure(e, true, deadline);/let first: Outcome = failure(e, true, deadline); assert e.kind == 8; return first;/'
done
echo "Nested transfers, three allocation failures, error forwarding and $count refusals passed."
