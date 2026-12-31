#!/bin/sh
# Independent optional byte buffers may jointly form a final owned record.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-buffer-assembly.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Buffer assembly failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[derive(Copy)] struct Span { k: bool }
struct Packet { ok: bool, path: Vec<u8>, key: Vec<u8>, port: u16, head: Vec<u8> }
fn no_packet() -> Packet uses alloc {
    Packet { ok: false, path: vec_new(), key: vec_new(), port: 0, head: vec_new() }
}
fn wrap(value: &[u8], ok: bool) -> Option<Vec<u8>> uses alloc {
    if !ok { return None; }
    let mut bytes: Vec<u8> = vec_new();
    let ready: bool = vec_try_reserve(&mut bytes, value.len());
    if !ready { return None; }
    vec_extend_from_slice(&mut bytes, &value);
    Some(bytes)
}
fn assemble(input: &[u8], fail: u8) -> Packet uses alloc {
    let s: Option<Span> = Some(Span { k: fail != 1 });
    let path: Option<Vec<u8>> = match s { Some(x) => wrap(&input, x.k), None => None };
    let key: Option<Vec<u8>> = wrap(b"K", fail != 2);
    let head: Option<Vec<u8>> = wrap(b"Hdr", fail != 3);
    let port: u16 = 44;
    match path {
        None => no_packet(),
        Some(p) => match key {
            None => no_packet(),
            Some(k) => match head {
                None => no_packet(),
                Some(h) => {
                    if p.len() == 0 || h.len() == 0 {
                        return no_packet();
                    }
                    Packet { ok: true, path: p, key: k, port: port, head: h }
                }
            },
        },
    }
}
fn main() uses io,alloc {
    let r: Packet = assemble(b"xyz", 0);
    print_bool(r.ok);
    print_uint(r.port as u64);
    print_bytes(&r.path);
    print_bytes(&r.key);
    print_bytes(&r.head);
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
try_both success '' true44xyzKHdr
try_both no-path 's/b"xyz", 0/b"xyz", 1/' false0
try_both no-key 's/b"xyz", 0/b"xyz", 2/' false0
try_both no-head 's/b"xyz", 0/b"xyz", 3/' false0
try_both refused 's/b"xyz", 0/b"", 0/' false0
try_both direct '/if p.len()/,/^                    }$/d' true44xyzKHdr
try_both status '/if p.len()/,/^                    }$/c\
                    let accepted: bool = p.len() > 0 \&\& h.len() > 0;
s/ok: true, path: p/ok: accepted, path: p/' true44xyzKHdr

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
reject repeated-value 's/path: p, key: k/path: p, key: p/'
reject repeated-host 's/head: h }/head: k }/'
reject repeated-source 's/match key {/match path {/'
reject duplicate-field 's/path: p, key: k/key: p, key: k/'
reject no-source 's/path: p, key: k/path: input, key: k/'
reject unknown 's/path: p, key: k/path: x, key: k/'
reject wrong-type 's/path: p, key: k/path: port, key: k/'
reject wrong-scalar 's/port: port, head: h/port: p, head: h/'
reject selector 's/head: h }/head: h.len() }/'
reject no-capture 's/Some(h)/Some(_)/'
reject moved-key 's/^                    if p.len()/                    let mut v: Vec<u8> = k; if p.len()/'
reject use-after 's/^                    Packet {/                    let packet: Packet = Packet {/;s/head: h }$/head: h }; let n: usize = k.len(); packet/'
echo "Buffer assembly passed seven monitored paths in both modes and $n refusals."
