#!/bin/sh
# A named mutable byte vector can be emptied without reserving or leaking storage.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-clear-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Byte vector replacement failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
fn clear(out: &mut Vec<u8>) -> usize
    ensures result == old(out).len() && out.len() == 0
{
    let prior: Vec<u8> = mem_replace(&mut out, vec_new());
    prior.len()
}
fn main() uses io,alloc {
    let mut out: Vec<u8> = vec_new();
    let reserved: bool = vec_try_reserve(&mut out, 3);
    if !reserved { return; }
    vec_extend_from_slice(&mut out, b"abc");
    let n: usize = clear(&mut out);
    let empty: usize = clear(&mut out);
    let more: bool = vec_try_reserve(&mut out, 2);
    if !more { return; }
    vec_extend_from_slice(&mut out, b"xy");
    print_uint(n as u64);
    print_uint(empty as u64);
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
try_both reused '' 30xy
try_both empty 's/b"abc"/b""/' 00xy
try_both returned 's/    prior.len()/    return prior.len();/' 30xy

sed 's/== old(out).len()/== old(out).len() + 1/' "$tmp/main" > "$tmp/false"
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
reject no-mut 's/mem_replace(&mut out/mem_replace(\&out/'
reject not-writable 's/out: &mut Vec/out: \&Vec/'
reject mismatched-type 's/let prior: Vec<u8>/let prior: Vec<u32>/'
reject slice 's/out: &mut Vec<u8>/out: \&mut [u8]/'
reject same-name 's/let prior: Vec<u8>/let out: Vec<u8>/;s/prior.len()/out.len()/'
reject wrong-target 's/mem_replace(&mut out/mem_replace(\&mut missing/'
reject wrong-constructor 's/, vec_new());/, vec_empty());/'
reject args 's/, vec_new());/, vec_new(0));/'
reject trailing-call 's/, vec_new());/, vec_new()());/'
reject trailing-value 's/, vec_new());/, vec_new(), vec_new());/'
reject tail 's/, vec_new());/, vec_new()) + 1;/'
echo "Byte vector replacement passed three monitored paths in both modes, one checked trap and $n refusals."
