#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-projection.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Byte-vector projection failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct State { buf: Vec<u8>, used: usize }
fn compact(st: &mut State, from: usize) {
    let len: usize = st.buf.len();
    if from > st.used || st.used > len { return; }
    let n: usize = st.used - from;
    for k in 0..n
        invariant from + n <= len && len == st.buf.len()
    {
        st.buf[k] = st.buf[from + k];
    }
    st.used = n;
}
fn take(st: &mut State) -> Vec<u8> uses alloc {
    mem_replace(&mut st.buf, vec_new())
}
fn clear(st: &mut State) -> u8 uses alloc {
    let prior: Vec<u8> = take(&mut st);
    prior[0]
}
fn grow(st: &mut State) -> u8 uses alloc {
    let ok: bool = vec_try_reserve(&mut st.buf, 65535);
    assert ok;
    70
}
fn main() uses io, alloc {
    let mut st: State = State { buf: vec_new(), used: 4 };
    let ok: bool = vec_try_reserve(&mut st.buf, 4);
    assert ok;
    vec_extend_from_slice(&mut st.buf, b"ABCD");
    compact(&mut st, 1);
    st.buf[0] = grow(&mut st);
    st.buf[0] += 1;
    st.buf[1] ^= 1;
    print_bytes(&st.buf[0..st.used]);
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
    [ "$("$tmp/client")" = GBD ] || fail client
done
# If the right operand moves storage, the indexed write must resolve
# its address again and check the new length. No stale pointer survives.
trap_case() {
    sed "$2" "$tmp/main" > "$tmp/trap"
    if cmp -s "$tmp/main" "$tmp/trap"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        "$tool" < "$tmp/trap" > "$tmp/client.c" || fail "compile $1"
        link
        rc=0
        "$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
        [ "$rc" -eq 101 ] || fail "missed $1 (exit $rc)"
    done
}
trap_case replaced 's/st.buf\[0\] = grow/st.buf[0] = clear/'
trap_case short-after-read 's/st.buf\[0\] = grow/st.buf[0] += clear/'
trap_case index 's/st.buf\[0\] = grow/st.buf[4] = grow/'
trap_case read 's/st.buf\[from + k\]/st.buf[from + k + 1]/'
trap_case overflow 's/st.buf\[0\] += 1/st.buf[0] += 255/'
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
reject shared 's/fn compact(st: \&mut State/fn compact(st: \&State/;s/compact(\&mut st/compact(\&st/;s/st.used = n;/assert true;/'
reject absent 's/st.buf\[k\] =/st.missing[k] =/'
reject scalar 's/st.buf\[k\] =/st.used[k] =/'
reject empty 's/st.buf\[k\] =/st.buf[] =/'
reject range 's/st.buf\[k\] =/st.buf[0..k] =/'
reject wrong-index 's/st.buf\[k\] =/st.buf[true] =/'
reject rhs-type 's/st.buf\[k\] = st.buf\[from + k\]/st.buf[k] = 2u32/'
reject rhs-range 's/st.buf\[k\] = st.buf\[from + k\]/st.buf[k] = 256/'
reject missing-alloc 's/fn grow(st: \&mut State) -> u8 uses alloc/fn grow(st: \&mut State) -> u8/'
reject immutable 's/fn main()/fn bad(st: State) { st.buf[0] = 1; } fn main()/'
echo "Byte-vector projection passed both modes, five runtime traps and $n refusals."
