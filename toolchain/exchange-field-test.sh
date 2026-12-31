#!/bin/sh
# Check both replacement and partial initialization with live allocation counts.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-exchange.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Record exchange failed ($1)" >&2; exit 1; }
cat > "$tmp/queue" <<'MKT'
struct Inner { bytes: Vec<u8>, ready: bool }
struct Job { state: u64, work: Inner, padding: Vec<u8> }
struct Board { idle: Vec<u64>, closed: bool }
fn no_work() -> Inner uses alloc {
    Inner { bytes: vec_new(), ready: false }
}
fn close_board(b: &mut Board) -> Vec<u64> uses alloc {
    b.closed = true;
    mem_replace(&mut b.idle, vec_new())
}
fn taken_work(t: Job) -> Inner uses alloc {
    let mut q: Job = t;
    mem_replace(&mut q.work, no_work())
}
fn main() uses alloc {
    let mut ids: Vec<u64> = vec_new();
    let ok = vec_try_reserve(&mut ids, 2);
    assert ok;
    vec_push(&mut ids, 31);
    vec_push(&mut ids, 37);
    let mut board = Board { idle: ids, closed: false };
    let live: Vec<u64> = close_board(&mut board);
    assert live.len() == 2 && live[0] == 31 && live[1] == 37;
    assert board.closed && board.idle.len() == 0;
    let empty: Vec<u64> = close_board(&mut board);
    assert empty.len() == 0;
    let mut round: usize = 0;
    while round < 2
        decreases 2 - round
    {
        let mut data: Vec<u8> = vec_new();
        let mut pad: Vec<u8> = vec_new();
        let ok_data = vec_try_reserve(&mut data, 1);
        let ok_pad = vec_try_reserve(&mut pad, 4);
        assert ok_data && ok_pad;
        vec_push(&mut data, 23);
        let inner: Inner = Inner { bytes: data, ready: true };
        let issued: Job = Job { state: 3, work: inner, padding: pad };
        let done: Inner = taken_work(issued);
        assert done.ready && done.bytes.len() == 1 && done.bytes[0] == 23;
        round += 1;
    }
}
MKT
cat > "$tmp/clone" <<'MKT'
struct Peer { host: Vec<u8>, port: u32, roots: Vec<u8>, key: Vec<u8> }
fn copied(s: &[u8]) -> Option<Vec<u8>> uses alloc {
    let mut v: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, s.len());
    if !ok { return None; }
    vec_extend_from_slice(&mut v, &s);
    Some(v)
}
fn clone_peer(t: &Peer) -> Option<Peer> uses alloc {
    Some(Peer {
        host: copied(&t.host)?,
        port: t.port,
        roots: copied(&t.roots)?,
        key: copied(&t.key)?,
    })
}
fn main() uses alloc, io {
    let mut host: Vec<u8> = vec_new();
    let mut roots: Vec<u8> = vec_new();
    let mut key: Vec<u8> = vec_new();
    let a = vec_try_reserve(&mut host, 1);
    let b = vec_try_reserve(&mut roots, 1);
    let c = vec_try_reserve(&mut key, 1);
    assert a && b && c;
    vec_push(&mut host, 47);
    vec_push(&mut roots, 28);
    vec_push(&mut key, 63);
    let peer: Peer = Peer { host: host, port: 9, roots: roots, key: key };
    let made: Option<Peer> = clone_peer(&peer);
    match made {
        Some(p) => {
            assert p.host[0] == 47 && p.port == 9 && p.roots[0] == 28 && p.key[0] == 63;
            print_uint(1);
        }
        None => print_uint(0),
    }
    assert peer.host[0] == 47 && peer.roots[0] == 28 && peer.key[0] == 63;
}
MKT
cat > "$tmp/delivery" <<'MKT'
#[derive(Copy)]
struct Receipt { n: u64 }
struct Done { code: Receipt, body: Vec<u8>, header: Vec<u8> }
struct Boxed { done: Done, ok: bool }
struct Reply { body: Vec<u8>, header: Vec<u8> }
fn blank() -> Done uses alloc {
    Done { code: Receipt { n: 0 }, body: vec_new(), header: vec_new() }
}
fn open_box(c: Boxed) -> Done uses alloc {
    let mut q: Boxed = c;
    mem_replace(&mut q.done, blank())
}
fn fill(d: Done, reply: &mut Reply) -> Receipt uses alloc {
    let mut q: Done = d;
    let b: Vec<u8> = mem_replace(&mut q.body, vec_new());
    let h: Vec<u8> = mem_replace(&mut q.header, vec_new());
    let old_b: Vec<u8> = mem_replace(&mut reply.body, b);
    let old_h: Vec<u8> = mem_replace(&mut reply.header, h);
    let r: Receipt = q.code;
    r
}
fn test(reply: &mut Reply, good: bool) -> Receipt uses alloc {
    let mut turn: usize = 0;
    while turn < 2 decreases 2 - turn {
        turn += 1;
        let mut b: Vec<u8> = vec_new();
        let mut h: Vec<u8> = vec_new();
        let okb = vec_try_reserve(&mut b, 1);
        let okh = vec_try_reserve(&mut h, 1);
        assert okb && okh;
        vec_push(&mut b, 17);
        vec_push(&mut h, 91);
        let d: Done = Done { code: Receipt { n: 2 }, body: b, header: h };
        let delivered: Boxed = Boxed { done: d, ok: good };
        if delivered.ok {
            return fill(open_box(delivered), &mut reply);
        }
        if !delivered.ok { return Receipt { n: 0 }; }
    }
    Receipt { n: 0 }
}
fn main() uses alloc {
    let mut reply: Reply = Reply { body: vec_new(), header: vec_new() };
    let first: Receipt = test(&mut reply, true);
    let second: Receipt = test(&mut reply, true);
    let failed: Receipt = test(&mut reply, false);
    assert first.n == 2 && second.n == 2 && failed.n == 0;
    assert reply.body[0] == 17 && reply.header[0] == 91;
}
MKT
cat > "$tmp/optional" <<'MKT'
struct Link { body: Vec<u8>, header: Vec<u8> }
fn prepare(yes: bool) -> Option<Link> uses alloc {
    if !yes { return None; }
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data, 1);
    assert ok;
    vec_push(&mut data, 18);
    let link: Link = Link { body: data, header: vec_new() };
    Some(link)
}
fn apply(yes: bool) -> u64 uses alloc {
    let made: Option<Link> = prepare(yes);
    let mut link: Link = match made {
        Some(l) => l,
        None => {
            return 0;
        }
    };
    let observed: u8 = link.body[0];
    let ok = vec_try_reserve(&mut link.header, 1);
    assert ok;
    vec_push(&mut link.header, observed);
    assert link.header.len() == 1;
    let rc: i64 = os_wipe(&mut link.body);
    assert rc == 0 && link.body[0] == 0;
    link.header[0] as u64
}
fn main() uses alloc {
    let x: u64 = apply(true);
    let y: u64 = apply(false);
    assert x == 18 && y == 0;
}
MKT
cat > "$tmp/gate" <<'MKT'
struct Inner { bytes: Vec<u8>, ready: bool }
struct Job { state: u64, work: Inner, padding: Vec<u8> }
struct Board { tick: u64 }
struct Finished { count: u64 }
fn put(b: &mut Board, tick: u64, item: Job) -> Finished uses alloc {
    assert item.state == 3 && item.padding[0] == 49 && item.work.ready;
    b.tick = tick;
    Finished { count: b.tick }
}
fn make_job() -> Job uses alloc {
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data, 1);
    assert ok;
    vec_push(&mut data, 49);
    let blank: Inner = Inner { bytes: vec_new(), ready: true };
    Job { state: 1, work: blank, padding: data }
}
fn pull(b: &mut Board) -> Job uses alloc {
    let mut reply: Job = make_job();
    reply.state = b.tick;
    reply
}
fn tick(b: &mut Board) -> u64 { b.tick }
fn inspect(cell: &Shared<Mutex<Board>>) -> u64 uses thread {
    cell.with_lock(|b: &mut Board| tick(&mut b))
}
fn clear(t: Job) {
    let mut q: Job = t;
    let rc: i64 = os_wipe(&mut q.padding);
    assert rc == 0 && q.padding[0] == 0;
}
fn drive(cell: &Shared<Mutex<Board>>) -> u64 uses alloc, thread {
    let mut i: u64 = 0;
    while i < 2
        decreases 2 - i
    {
        let mut data: Vec<u8> = vec_new();
        let mut pad: Vec<u8> = vec_new();
        let ok1 = vec_try_reserve(&mut data, 1);
        let ok2 = vec_try_reserve(&mut pad, 1);
        assert ok1 && ok2;
        vec_push(&mut data, 23);
        vec_push(&mut pad, 49);
        let inner: Inner = Inner { bytes: data, ready: true };
        let entry: Job = Job { state: 3, work: inner, padding: pad };
        let ready: Finished = cell.with_lock(move |b: &mut Board| put(&mut b, i, entry));
        let n: u64 = inspect(&cell);
        assert ready.count == i && n == i;
        let out: Job = cell.with_lock(|b: &mut Board| pull(&mut b));
        assert out.state == i && out.padding[0] == 49 && out.work.ready;
        clear(out);
        i += 1;
    }
    i
}
fn main() uses alloc, thread, io {
    let made: Option<Shared<Mutex<Board>>> = shared_try_new(Mutex::new(Board { tick: 0 }));
    match made {
        Some(cell) => {
            let n: u64 = drive(&cell);
            print_uint(n);
        }
        None => print_uint(0),
    }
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
    return live || attempt != atoi(argv[2]) ? 42 : rc;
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
    cp "$tmp/queue" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    "$tmp/run" 0 5 || fail "queue cleanup"
    count=0
    reject 's/\&mut b.idle/\&b.idle/'
    reject 's/\&mut b.idle/\&mut b.closed/'
    reject 's/b.idle, vec_new()/b.idle, vec_new(1)/'
    reject 's/\&mut q.work/\&mut q.padding/'
    reject 's/\&mut q.work/\&q.work/'
    reject 's/q.work, no_work()/q.work, q.work/'
    reject 's/let mut q: Job/let q: Job/'
    reject 's/let mut q: Job = t;/let mut q: Job = t; assert t.state == 3;/'
    reject 's/taken_work(issued);/taken_work(issued); assert issued.state == 3;/'
    reject 's/let done: Inner = taken_work(issued);/let again: Inner = taken_work(issued); let done: Inner = taken_work(issued);/'
    reject 's/let done: Inner = taken_work(issued);/while true decreases 1 { let copy: Inner = taken_work(issued); } let done: Inner = no_work();/'
    cp "$tmp/delivery" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    "$tmp/run" 0 6 || fail "reply cleanup"
    reject 's/fill(open_box(delivered), \&mut reply)/fill(open_box(delivered), \&reply)/'
    reject 's/fill(open_box(delivered), \&mut reply)/fill(open_box(delivered), \&mut delivered)/'
    reject 's/fill(open_box(delivered), \&mut reply)/fill(delivered.done, \&mut reply)/'
    reject 's/fill(open_box(delivered), \&mut reply)/fill(open_box(delivered), \&mut reply, delivered)/'
    reject 's/let mut q: Done = d;/let mut q: Done = d; assert d.body.len() == 0;/'
    reject 's/let mut q: Done = d;/let mut q: Done = d; let again: Done = d;/'
    reject 's/mut reply.body, b/mut reply.body, h/'
    reject 's/return fill(open_box(delivered), \&mut reply);/let first: Receipt = fill(open_box(delivered), \&mut reply);/'
    reject 's/return fill(open_box(delivered), \&mut reply);/return fill(open_box(delivered), \&mut delivered.done);/'
    cp "$tmp/optional" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    "$tmp/run" 0 2 || fail "optional cleanup"
    reject 's/let mut link: Link = match/let link: Link = match/'
    reject 's/let observed: u8/let extra: Option<Link> = made; let observed: u8/'
    reject 's/Some(l) => l/Some(l) => made/'
    reject 's/Some(l) => l/Some(l) => l.body/'
    reject 's/return 0;/let unused: u64 = 0;/'
    reject 's/let mut link: Link = match/let n: usize = 0; let mut link: Link = match/'
    reject 's/let ok = vec_try_reserve(\&mut link.header, 1);/let ok = vec_try_reserve(\&mut link.header, link.header.len());/'
    cp "$tmp/gate" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    "$tmp/run" 0 6 > "$tmp/out" || fail "lock cleanup"
    [ "$(cat "$tmp/out")" = 2 ] || fail "lock result"
    reject 's/with_lock(move |/with_lock(|/'
    reject 's/fn make_job() -> Job uses alloc/fn make_job() -> Job uses alloc, thread/'
    reject 's/fn make_job() -> Job uses alloc {/fn make_job() -> Job uses alloc { let nested: Job = make_job();/'
    reject 's/tick(\&mut b)/tick(\&b)/'
    reject 's/fn inspect(cell: \&Shared<Mutex<Board>>) -> u64/fn inspect(cell: \&Shared<Mutex<Board>>) -> bool/'
    reject 's/put(\&mut b, i, entry)/put(\&mut b, i, inner)/'
    reject 's/assert ready.count/assert entry.state == 3; assert ready.count/'
    reject 's/clear(out);/clear(out); clear(out);/'
    reject 's/clear(out);/clear(out); assert out.state == i;/'
    reject 's/let mut q: Job = t;/let q: Job = t;/'
    reject 's/os_wipe(\&mut q.padding)/os_wipe(\&q.padding)/'
    reject 's/os_wipe(\&mut q.padding)/os_wipe(\&mut q.state)/'
    reject 's/put(\&mut b, i, entry)/put(\&mut b, i, entry, entry)/'
    reject 's/        let ready: Finished/        while false decreases 1 { let dummy: Finished = cell.with_lock(move |b: \&mut Board| put(\&mut b, i, entry)); } let ready: Finished/'
    cp "$tmp/clone" "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/monitor.c" -o "$tmp/run"
    for n in 0 4 5 6; do
        limit=$n
        expected=0
        if [ "$n" -eq 0 ]; then limit=6; expected=1; fi
        "$tmp/run" "$n" "$limit" > "$tmp/out" || fail "return $n"
        [ "$(cat "$tmp/out")" = "$expected" ] || fail "result $n"
    done
    reject 's/host: copied(\&t.host)?/host: copied(\&t.host)/'
    reject 's/roots: copied(\&t.roots)?/roots: copied(\&mut t.roots)?/'
    reject 's/key: copied(\&t.key)?/key: copied(\&t.port)?/'
    reject 's/port: t.port/port: copied(\&t.key)?/'
    reject 's/Some(Peer {/let extra: Vec<u8> = vec_new(); Some(Peer {/'
    reject 's/clone_peer(t: \&Peer) -> Option<Peer> uses alloc/clone_peer(t: \&Peer) -> Option<Peer>/'
done
echo "Terminal vector and record exchange, three partial construction failures and $count refusals passed."
