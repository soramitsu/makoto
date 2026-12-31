#!/bin/sh
# A match may fill a local owner and one final branch may take it.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-selected-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Selected buffer failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[derive(Copy)]
struct Ticket { id: u64 }
#[derive(Copy)]
struct Stamp { id: u64, width: usize }
fn make(ok: bool) -> Option<Vec<u8>> uses alloc {
    if !ok { return None; }
    let mut bytes: Vec<u8> = vec_new();
    let ready: bool = vec_try_reserve(&mut bytes, 3);
    if !ready { return None; }
    vec_extend_from_slice(&mut bytes, b"abc");
    Some(bytes)
}
fn route(t: &Ticket, path: &[u8], msg: Vec<u8>, out: &mut Vec<u8>) -> Stamp uses alloc
    ensures result.width == path.len()
    ensures out.len() == msg.len()
{
    let was: Vec<u8> = mem_replace(&mut out, msg);
    Stamp { id: t.id, width: path.len() }
}
fn choose(t: &Ticket, mode: u8, out: &mut Vec<u8>) -> usize uses alloc {
    let mut msg: Vec<u8> = vec_new();
    let space: bool = vec_try_reserve(&mut msg, 1);
    if !space { return 0; }
    vec_extend_from_slice(&mut msg, b"z");
    if mode != 4 {
        let made: Option<Vec<u8>> = make(mode != 0);
        match made {
            Some(m) => { msg = m; }
            None => { return 0; }
        }
    }
    let reply: Stamp = if mode == 1 {
        let path: [u8; 1] = [97];
        route(&t, &path, msg, &mut out)
    } else if mode == 2 {
        let path: [u8; 2] = [97, 98];
        route(&t, &path, msg, &mut out)
    } else {
        let path: [u8; 3] = [97, 98, 99];
        route(&t, &path, msg, &mut out)
    };
    reply.width
}
fn main() uses io, alloc {
    let t: Ticket = Ticket { id: 1 };
    let mut out: Vec<u8> = vec_new();
    let n: usize = choose(&t, 1, &mut out);
    print_uint(n as u64);
    print_bytes(&out);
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
try_both first '' 1abc
try_both second 's/choose(\&t, 1/choose(\&t, 2/' 2abc
try_both last 's/choose(\&t, 1/choose(\&t, 3/' 3abc
try_both fresh 's/choose(\&t, 1/choose(\&t, 4/' 3z
try_both none 's/choose(\&t, 1/choose(\&t, 0/' 0

sed 's/== path.len()/!= path.len()/' "$tmp/main" > "$tmp/false"
"$checked" < "$tmp/false" > "$tmp/client.c" || fail false
link
rc=0
"$tmp/client" > "$tmp/out" 2> "$tmp/diag" || rc=$?
[ "$rc" = 101 ] || fail "accepted false postcondition $rc"
grep -q 'Makoto runtime check failed' "$tmp/diag" || fail "runtime diagnostic"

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
reject immutable 's/let mut msg:/let msg:/'
reject source-reuse 's/^        }$/        } match made { None => {} Some(q) => {} }/'
reject prior-match 's/match made {/match made { Some(q) => {} None => {} } match made {/'
reject use-after 's/msg = m;/msg = m; let n: usize = m.len();/'
reject double-assignment 's/msg = m;/msg = m; msg = m;/'
reject no-owner 's/msg = m;/msg = b"x";/'
reject wrong-capture 's/msg = m;/msg = made;/'
reject no-capture 's/Some(m)/Some(_)/'
reject self-move 's/msg = m;/msg = msg;/'
reject use-after-join 's/    reply.width/    reply.width + msg.len()/'
reject borrow-alias 's/route(\&t, \&path, msg, \&mut out)/route(\&t, \&msg, msg, \&mut out)/'
reject write-alias 's/route(\&t, \&path, msg, \&mut out)/route(\&t, \&path, msg, \&mut msg)/'
reject twice-in-one-branch 's/let path: \[u8; 1\] = \[97\];/& let again: Stamp = route(\&t, \&path, msg, \&mut out);/'
reject bad-later-branch 's/let path: \[u8; 3\] = \[97, 98, 99\];/let path: [u32; 3] = [97, 98, 99];/'
echo "Selected buffer passed five monitored paths in both modes, one checked trap and $n refusals."
