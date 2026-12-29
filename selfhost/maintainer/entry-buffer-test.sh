#!/bin/sh
# The previous entry bytes survive exchanging and dropping their owner.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-entry-buffer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Entry byte projections failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct Packet { data: Vec<u8> }
fn exchange(c: &mut Packet) -> usize uses alloc
    requires c.data.len() == 3 && c.data[1] == 98
    ensures result == old(c).data.len()
    ensures c.data.len() == 0
    ensures result == 3 ==> old(c).data[1] == 98
{
    let old_data: Vec<u8> = mem_replace(&mut c.data, vec_new());
    old_data.len()
}
fn main() uses io,alloc {
    let mut p: Packet = Packet { data: vec_new() };
    let space: bool = vec_try_reserve(&mut p.data, 3);
    if !space { return; }
    vec_extend_from_slice(&mut p.data, b"abc");
    let n: usize = exchange(&mut p);
    print_uint(n as u64);
    print_uint(p.data.len() as u64);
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
try_both success '' 30
try_both other-form 's/old(c).data/old(c.data)/g' 30

trap_case() {
    sed "$2" "$tmp/main" > "$tmp/trap"
    if cmp -s "$tmp/main" "$tmp/trap"; then fail "unchanged $1"; fi
    "$checked" < "$tmp/trap" > "$tmp/client.c" || fail "compiling $1"
    link
    rc=0
    "$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
    [ "$rc" -eq 101 ] || fail "missed $1 (exit $rc)"
    grep -q 'Makoto runtime check failed' "$tmp/diag" || fail "runtime diagnostic"
}
trap_case length 's/result == old(c).data.len()/result < old(c).data.len()/'
trap_case byte 's/old(c).data\[1\] == 98/old(c).data[1] == 97/'
trap_case bounds 's/old(c).data\[1\]/old(c).data[3]/'
trap_case precondition 's/b"abc"/b"axc"/'

n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    if "$checked" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
    grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    n=$((n+1))
}
reject missing 's/old(c).data.len()/old(c).missing.len()/'
reject wrong-method 's/old(c).data.len()/old(c).data.size()/'
reject malformed 's/old(c).data.len()/old(c).data.len(1)/'
reject bad-index 's/old(c).data\[1\]/old(c).data[true]/'
reject empty-index 's/old(c).data\[1\]/old(c).data[]/'
reject trailing 's/old(c).data\[1\]/old(c).data[1][0]/'
reject old-precondition 's/requires c.data.len()/requires old(c).data.len()/'
reject unknown 's/old(c).data.len()/old(missing).data.len()/'
echo "Entry byte projections passed both modes, four checked traps and $n refusals."
