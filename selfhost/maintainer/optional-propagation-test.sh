#!/bin/sh
# Observe every partial constructor exit using the common allocation monitor.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-propagate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Optional handle propagation failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct Handle { cell: Option<Shared<Mutex<Count>>> }
struct Count { n: usize }
struct Client { reads: Option<Handle>, writes: Option<Handle>, token: Vec<u8> }
struct Request { host: Vec<u8>, port: u16, key: Vec<u8>, data: Vec<u8> }
fn copy(s: &[u8]) -> Option<Vec<u8>> uses alloc {
    if s.len() == 0 { return None; }
    let mut v: Vec<u8> = vec_new();
    let reserved: bool = vec_try_reserve(&mut v, s.len());
    if !reserved { return None; }
    vec_extend_from_slice(&mut v, &s);
    Some(v)
}
fn read(t: &Request) -> Option<Handle> uses alloc, thread {
    let fresh: Option<Shared<Mutex<Count>>> = shared_try_new(Mutex::new(Count { n: t.host.len() }));
    match fresh {
        Some(cell) => Some(Handle { cell: Some(shared_clone(&cell)) }),
        None => None,
    }
}
fn active(h: &Handle) -> bool { match h.cell { Some(_) => true, None => false } }
fn forget(t: Request) {
    let mut gone: Request = t;
}
fn connect(host: &[u8], key: &[u8], data: &[u8], token: &[u8]) -> Option<Client> uses alloc, thread {
    if host.len() == 0 { return None; }
    let h: Vec<u8> = copy(&host)?;
    let t: Request = Request { host: h, port: 2, key: copy(&key)?, data: copy(&data)? };
    let writes: Option<Handle> = read(&t);
    let reads: Option<Handle> = read(&t);
    forget(t);
    let w: Handle = match writes {
        Some(p) => p,
        None => {
            match reads {
                Some(r) => { let state: bool = active(&r); }
                None => {}
            }
            return None;
        }
    };
    match reads {
        None => { let state: bool = active(&w); None }
        Some(r) => Some(Client { reads: Some(r), writes: Some(w), token: copy(&token)? }),
    }
}
fn share(p: &Handle) -> Option<Handle> {
    match p.cell {
        None => None,
        Some(cell) => Some(Handle { cell: Some(shared_clone(&cell)) }),
    }
}
fn renew(c: &Client, token: &[u8]) -> Option<Client> uses alloc {
    if token.len() == 0 { return None; }
    let writes: Option<Handle> = match c.writes { Some(p) => share(&p), None => None };
    let reads: Option<Handle> = match c.reads { Some(p) => share(&p), None => None };
    let w: Handle = writes?;
    let r: Handle = reads?;
    let t: Vec<u8> = copy(&token)?;
    Some(Client { writes: Some(w), reads: Some(r), token: t })
}
fn report(c: &Client) uses io {
    match c.reads { Some(p) => { let state: bool = active(&p); print_bool(state); } None => {} }
    match c.writes { Some(p) => { let state: bool = active(&p); print_bool(state); } None => {} }
    print_bytes(&c.token);
}
fn renew_report(c: &Client) uses io, alloc {
    let fresh: Option<Client> = renew(&c, b"new");
    match fresh { Some(x) => { report(&x); } None => { print_uint(0); } }
    report(&c);
}
fn main() uses io,alloc,thread {
    let r: Option<Client> = connect(b"abc", b"def", b"ghi", b"jkl");
    match r { Some(c) => { renew_report(&c); } None => { print_uint(0); } }
}
MKT
monitor="${MONITOR_FILE:-$(dirname "$0")/record-transfer-test.sh}"
awk '/^#define _DARWIN_C_SOURCE$/{p=1} /^C$/{exit} p{print}' "$monitor" > "$tmp/monitor.c"
[ -s "$tmp/monitor.c" ] || fail monitor
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/monitor.c" -o "$tmp/client"
}

try_both() {
    sed "$2" "$tmp/main" > "$tmp/input"
    for tool in "$regular" "$checked"; do
        "$tool" < "$tmp/input" > "$tmp/client.c" || fail "compile $1"
        link
        out=$("$tmp/client") || fail "run $1"
        [ "$out" = "$3" ] || fail "answer $1 gave $out"
    done
}
try_both success '' truetruenewtruetruejkl
try_both empty 's/b"new"/b""/' 0truetruejkl
try_both no-first 's/let writes: Option<Handle> = match c.writes .*;/let writes: Option<Handle> = None;/' 0truetruejkl
try_both no-second 's/let reads: Option<Handle> = match c.reads .*;/let reads: Option<Handle> = None;/' 0truetruejkl
try_both no-copy 's/let t: Vec<u8> = copy(\&token)?/let t: Vec<u8> = copy(b"")?/' 0truetruejkl

n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject duplicate 's/let r: Handle = reads?/let r: Handle = writes?/'
reject duplicate-member 's/writes: Some(w), reads: Some(r)/writes: Some(w), reads: Some(w)/'
reject later-use 's/let r: Handle = reads?/match writes { None => {} Some(x) => {} } let r: Handle = reads?/'
reject earlier-use 's/let w: Handle = writes?/match writes { None => {} Some(x) => {} } let w: Handle = writes?/'
reject borrowed 's/let r: Handle = reads?/let r: Handle = c.reads?/'
reject wrong-kind 's/let r: Handle = reads?/let r: Request = reads?/'
reject no-question 's/let r: Handle = reads?/let r: Handle = reads/'
reject loop 's/let w: Handle = writes?;/while true { let w: Handle = writes?; }/'
reject no-alloc 's/fn renew(c: \&Client, token: \&\[u8\]) -> Option<Client> uses alloc/fn renew(c: \&Client, token: \&[u8]) -> Option<Client>/'
echo "Optional propagation passed five monitored paths in both modes and $n refusals."
