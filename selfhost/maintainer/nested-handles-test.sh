#!/bin/sh
# Observe every partial constructor exit using the common allocation monitor.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-handles.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Nested handle checks failed ($1)" >&2; exit 1; }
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
fn attached(c: &Client) -> bool
    ensures match c.writes { None => match c.reads { None => !result, Some(_) => result }, Some(_) => result }
{
    match c.writes {
        Some(_) => true,
        None => match c.reads { Some(_) => true, None => false },
    }
}
fn report(c: &Client) uses io {
    match c.reads { Some(p) => { let state: bool = active(&p); print_bool(state); } None => {} }
    match c.writes { Some(p) => { let state: bool = active(&p); print_bool(state); } None => {} }
    print_bytes(&c.token);
}
fn main() uses io,alloc,thread {
    let empty: Client = Client { writes: None, reads: None, token: vec_new() };
    let cold: bool = attached(&empty);
    print_bool(cold);
    let r: Option<Client> = connect(b"abc", b"def", b"ghi", b"jkl");
    match r { Some(c) => { let ready: bool = attached(&c); print_bool(ready); report(&c); } None => { print_uint(0); } }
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
try_both success '' falsetruetruetruejkl
try_both absent 's/b"jkl"/b""/' false0
for sedcmd in 's/None => !result/None => result/' 's/}, Some(_) => result/}, Some(_) => !result/'; do
    sed "$sedcmd" "$tmp/main" | "$checked" > "$tmp/client.c" || fail mutation
    link
    rc=0
    "$tmp/client" > "$tmp/out" 2> "$tmp/diag" || rc=$?
    [ "$rc" = 101 ] || fail "accepted mutation $rc"
    grep -q 'Makoto runtime check failed' "$tmp/diag" || fail "runtime diagnostic"
done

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
reject capture '/ensures match/s/Some(_)/Some(handle)/'
reject missing '/ensures match/s/c.reads/c.missing/'
reject scalar '/ensures match/s/c.reads/c.token/'
reject duplicate '/ensures match/s/Some(_) => result/None => result/'
reject untyped '/ensures match/s/!result/1u8/'
reject spill '/ensures match/s/!result/!result true/'
echo "Nested handle contracts passed two monitored paths, two checked traps and $n refusals."
