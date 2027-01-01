#!/bin/sh
# Request paths can consume a byte message, use a shared record field
# and replace a distinct mutable byte output. Only the chosen arm runs.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-request-dispatch.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Request dispatch failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[derive(Copy)]
struct Pool { key: u64 }
#[derive(Copy)]
struct Outcome { count: usize, marker: u64 }
struct Client { reads: Option<Pool>, writes: Option<Pool>, token: Vec<u8> }
fn call_on(p: &Pool, token: &[u8], path: &[u8], msg: Vec<u8>, max: usize, out: &mut Vec<u8>) -> Outcome
    uses alloc
    ensures result.count == msg.len()
{
    let n: usize = msg.len();
    let ready: bool = vec_try_reserve(&mut out, n);
    assert ready;
    assert token.len() + path.len() + n <= max;
    vec_extend_from_slice(&mut out, &msg);
    Outcome { count: n, marker: p.key }
}
fn no_pool() -> Outcome { Outcome { count: 0, marker: 0 } }
fn choose(c: &Client, read: bool, path: &[u8], msg: Vec<u8>, max: usize, out: &mut Vec<u8>) -> Outcome
    uses alloc
{
    if read {
        match c.reads {
            None => no_pool(),
            Some(p) => call_on(&p, &c.token, &path, msg, max, &mut out),
        }
    } else {
        match c.writes {
            None => no_pool(),
            Some(p) => call_on(&p, &c.token, &path, msg, max, &mut out),
        }
    }
}
fn limit(n: usize) -> usize { n + 8 }
fn send(c: &Client, read: bool, out: &mut Vec<u8>) -> u64 uses alloc {
    let mut msg: Vec<u8> = vec_new();
    let ready: bool = vec_try_reserve(&mut msg, 3);
    assert ready;
    vec_extend_from_slice(&mut msg, b"xyz");
    let path: [u8; 2] = [97, 98];
    let n: usize = 10;
    let o: Outcome = choose(&c, read, &path, msg, limit(n), &mut out);
    o.marker
}
fn main() uses alloc, io {
    let c: Client = Client { reads: Some(Pool { key: 2 }), writes: Some(Pool { key: 5 }), token: vec_new() };
    let mut out: Vec<u8> = vec_new();
    let one: u64 = send(&c, true, &mut out);
    let two: u64 = send(&c, false, &mut out);
    print_uint(one);
    print_uint(two);
    print_bytes(&out);
}
MKT
sed 's/reads: Some(Pool { key: 2 })/reads: None/' "$tmp/main" > "$tmp/absent"
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    for file in main absent; do
        expected=25xyzxyz
        if [ "$file" = absent ]; then expected=05xyz; fi
        "$tool" < "$tmp/$file" > "$tmp/client.c" || fail "compile $file"
        link
        out=$("$tmp/client") || fail "run $file"
        [ "$out" = "$expected" ] || fail "$file output $out"
    done
done
sed 's/result.count == msg.len()/result.count > msg.len()/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail mutation
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed output check $rc"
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
reject donor-output 's/limit(n), \&mut out/limit(n), \&mut msg/'

reject donor-view 's/read, \&path, msg/read, \&msg, msg/'
reject output-view 's/read, \&path, msg/read, \&out, msg/'
reject wrong-field 's/\&c.token/\&c.wrong/'
reject moved 's/^    o.marker$/    msg.len() as u64/'
reject reuse 's/^    o.marker$/    let other: Outcome = choose(\&c, true, \&path, msg, n, \&mut out); o.marker/'
reject impure 's/fn limit(n: usize) -> usize/fn limit(n: usize) -> usize uses alloc/'
reject captured 's/limit(n),/limit(msg.len()),/'
reject borrowed 's/limit(n),/limit(out.len()),/'
reject wrong-output 's/limit(n), \&mut out/limit(n), \&out/'
reject integer 's/limit(n),/false,/'
reject escaped 's/if read {/let answer: Outcome = if read {/;s/^    }$/    }; let after: usize = msg.len(); answer/'
echo "Request dispatch passed both modes with two routes, one checked trap and $n refusals."
