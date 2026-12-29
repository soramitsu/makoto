#!/bin/sh
# The record is changed, its buffer is exchanged, and the old allocation
# is freed before the postcondition reads the entry bytes.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prior-member.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Entry projection failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct State { buf: Vec<u8>, start: usize, used: usize, live: bool }
fn collect(st: &mut State, out: &mut [u8]) -> usize
    uses alloc
    ensures out.len() == old(out).len()
    ensures result <= out.len()
    ensures old(st.start) <= old(st.used) && old(st.used) <= old(st.buf).len()
        && old(st.used) - old(st.start) <= out.len()
        ==> result == old(st.used) - old(st.start) && st.start == 0 && st.used == 0
    ensures result > 0 ==> old(st.start) + result <= old(st.buf).len()
        && forall |j in 0..result| out[j] == old(st.buf)[old(st.start) + j]
    ensures result > 0 ==> old(st.live) && !st.live && st.buf.len() == 0
{
    if st.start > st.used || st.used > st.buf.len() { return 0; }
    let a: usize = st.start;
    let n: usize = st.used - a;
    if n > out.len() { return 0; }
    let mut k: usize = 0;
    while k < n
        invariant k <= n && a + n <= st.buf.len() && n <= out.len()
        invariant old(st.start) == a && old(st.used) == a + n
        invariant forall |j in 0..k| out[j] == old(st.buf)[old(st.start) + j]
        decreases n - k
    {
        out[k] = st.buf[a + k];
        st.buf[a + k] = 0;
        k += 1;
    }
    let gone: Vec<u8> = mem_replace(&mut st.buf, vec_new());
    st.start = 0;
    st.used = 0;
    st.live = false;
    n
}
fn main() uses io, alloc {
    let mut st: State = State { buf: vec_new(), start: 1, used: 4, live: true };
    let ok: bool = vec_try_reserve(&mut st.buf, 4);
    assert ok;
    vec_extend_from_slice(&mut st.buf, b"ABCD");
    let mut short: [u8; 1] = [0; 1];
    let zero: usize = collect(&mut st, &mut short);
    assert zero == 0 && st.start == 1 && st.used == 4;
    let mut out: [u8; 4] = [0; 4];
    let n: usize = collect(&mut st, &mut out);
    assert n == 3 && st.start == 0 && st.buf.len() == 0;
    print_bytes(&out[0..n]);
}
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    [ "$("$tmp/client")" = BCD ] || fail client
done
traps=0
trap_case() {
    sed "$2" "$tmp/main" > "$tmp/trap"
    if cmp -s "$tmp/main" "$tmp/trap"; then fail "unchanged $1"; fi
    "$checked" < "$tmp/trap" > "$tmp/client.c" || fail "compile $1"
    link
    rc=0
    "$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
    [ "$rc" -eq 101 ] || fail "missed $1 (exit $rc)"
    traps=$((traps+1))
}
trap_case changed 's/out\[k\] = st.buf\[a + k\];/out[k] = 1;/'
trap_case boolean 's/old(st.live) \&\&/!old(st.live) \&\&/'
trap_case length 's/+ result <= old(st.buf)/+ result < old(st.buf)/'
trap_case index 's/old(st.buf)\[old(st.start) + j\]/old(st.buf)[4]/'
trap_case negative 's/old(st.buf)\[old(st.start) + j\]/old(st.buf)[old(st.start) - 2]/'
trap_case post '/^        \&\& forall /s/old(st.start) + j/j/'
n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    if "$checked" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
    grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    n=$((n+1))
}
reject absent 's/old(st.start)/old(st.unknown)/'
reject scalar-length 's/old(st.buf).len()/old(st.start).len()/'
reject scalar-index 's/old(st.buf)\[/old(st.used)[/'
reject empty-index 's/old(st.buf)\[old(st.start) + j\]/old(st.buf)[]/'
reject boolean-index 's/old(st.buf)\[old(st.start) + j\]/old(st.buf)[true]/'
reject local 's/old(st.start) == a/old(a.start) == a/'
reject invalid-size 's/old(st.buf).len()/old(st.buf).len(1)/'
reject extra-field 's/old(st.start)/old(st.start.foo)/'
reject wrong-type 's/old(st.live) \&\&/old(st.start) \&\&/'
reject precondition 's/ensures out.len() == old(out).len()/requires old(st.start) == 1/'
reject escape 's/    n$/    old(st.start)/'
echo "Entry projections passed both modes, $traps checked traps and $n refusals."
