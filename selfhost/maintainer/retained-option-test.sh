#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-retained-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Retained option failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct Live { count: Atomic<u64> }
struct Service { state: Option<Shared<Live>> }
struct Session { bytes: Vec<u8>, server: Option<Service> }
fn new() -> Option<Service> uses alloc, thread {
    let state: Live = Live { count: atomic_new(8u64) };
    match shared_try_new(state) {
        Some(h) => Some(Service { state: Some(h) }),
        None => None,
    }
}
fn fork(s: &Service) -> Option<Service> {
    match s.state {
        Some(t) => Some(Service { state: Some(shared_clone(&t)) }),
        None => None,
    }
}
fn session(s: &Service) -> Session uses alloc {
    Session { bytes: vec_new(), server: fork(&s) }
}
fn value(t: &Live) -> u64 uses thread {
    let prior: u64 = atomic_fetch_add_wrap(&t.count, 1u64);
    prior
}
fn read(s: &Service) -> u64 uses thread {
    match s.state {
        Some(t) => value(&*t),
        None => 0,
    }
}
fn inspect(n: &Session) -> u64 uses thread {
    match n.server {
        Some(x) => read(&x),
        None => 0,
    }
}
fn main() uses io, alloc, thread {
    let made: Option<Service> = new();
    match made {
        Some(s) => {
            let keep: Session = session(&s);
            let a: u64 = inspect(&keep);
            let b: u64 = read(&s);
            print_uint(a);
            print_uint(b);
        }
        None => print_uint(0),
    }
}
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    [ "$("$tmp/client")" = 89 ] || fail execution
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
reject copy 's/struct Session/#[derive(Copy)] struct Session/'
reject duplicate 's/server: fork(\&s)/server: fork(\&s), server: fork(\&s)/'
reject escape 's/fn main()/fn escape(n: \&Session) -> Option<Service> { n.server } fn main()/'
reject alias 's/match n.server {/let other: Option<Service> = n.server; match other {/'
reject reassign 's/fn main()/fn clear(n: \&mut Session) { n.server = None; } fn main()/'
reject incorrect-field 's/server: Option<Service>/server: Option<Live>/'
reject hidden-vector 's/fn main()/struct Data { v: Vec<u8> } struct Envelope { slot: Option<Data> } fn main()/'
reject wrong-source 's/server: fork(\&s)/server: Some(s)/'
reject borrowed-move 's/Some(x) => read(\&x),/Some(x) => { let y: Service = x; read(\&y) }/'
reject changed-base 's/match n.server {/match n.missing {/'
reject wrong-type 's/server: fork(\&s)/server: 0u64/'
reject borrowed-reset 's/Some(x) => read(\&x),/Some(x) => { x.state = None; read(\&x) }/'
echo "Retained optional record fields passed with $n refusals."

