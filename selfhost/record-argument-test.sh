#!/bin/sh
# A reached inner None releases prior owners exactly once. It cannot
# call the unit writer or alter an externally supplied destination.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-argument-loan.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
mod layout;
struct Writer { n: u64 }
fn number(out: &mut Writer, n: u64) uses io {
    print_str("w");
    out.n = n;
}
fn read(out: &Writer) -> Option<u64> { Some(out.n) }
fn unsigned(data: &[u8], i: usize) -> Option<u64> uses io {
    print_str("u");
    if i >= data.len() { return None; }
    Some(data[i] as u64)
}
fn through(out: &mut Writer, i: usize) -> Option<()> uses io,alloc {
    let mut scratch: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut scratch,1);
    if !room { return None; }
    vec_push(&mut scratch,5);
    number(&mut out,layout::tag(i)?);
    Some(())
}
fn local(data: &[u8], i: usize) -> Option<u64> uses io {
    let mut out = Writer { n: 0 };
    let args = [0usize;1];
    if i >= args.len() { return None; }
    number(&mut out,unsigned(&data,args[i])?);
    Some(out.n)
}
fn main() -> u8 uses io,alloc {
    let mut out = Writer { n: 1 };
    let fail = through(&mut out,0);
    if fail != None || out.n != 1 { return 1; }
    let ok = through(&mut out,1);
    if ok != Some(()) || out.n != 97 { return 2; }
    if local(b"",0) != None { return 3; }
    if local(b"A",0) != Some(65) { return 4; }
    if local(b"B",1) != None { return 5; }
    0
}
#file layout
pub fn tag(i: usize) -> Option<u64> {
    print_str("t");
    if i == 0 { return None; }
    Some(97)
}
#spec layout
pub fn tag(i: usize) -> Option<u64> uses io
    ensures match result { Some(v) => v == 97, None => i == 0, };
example tag(0) admits None;
example tag(1) forbids Some(0);
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/reason" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/reason" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = ttwuuw
    awk '
        / = f_[0-9]+_tag\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 != "free(v_scratch.data);") exit 1
            if (getline <= 0 || $0 != "return (m_opt_unit ){0};}") exit 1
            incoming++
        }
        / = f_[0-9]+_unsigned\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 !~ /^storage_[0-9]+\(&v_out,0\);$/) exit 1
            if (getline <= 0 || $0 != "return (m_opt_u64 ){0};}") exit 1
            local++
        }
        END { if (incoming != 1 || local != 1) exit 1 }
    ' "$tmp/client.c" || { echo 'Missing release on nested failure' >&2; exit 1; }
    reject 's/layout::tag(i)?/read(\&out)?/'
    reject 's/unsigned(\&data,args\[i\])?/read(\&out)?/'
    reject 's/layout::tag(i)?/layout::tag(i)??/'
    reject 's/layout::tag(i)?/layout::tag(i)/'
    reject 's/layout::tag(i)?/layout::tag(i)? + 1/'
    reject 's/layout::tag(i)?/layout::tag(i)?,4/'
    reject 's/layout::tag(i)?/layout::tag(false)?/'
    reject 's/layout::tag(i)?/missing(i)?/'
    reject 's/number(\&mut out,layout/number(\&out,layout/'
    reject 's/number(\&mut out,layout/number(\&mut scratch,layout/'
    reject 's/number(\&mut out,layout/number(\&mut out.n,layout/'
    reject 's/let mut out = Writer { n: 0 }/let out = Writer { n: 0 }/'
    reject '/^fn through/s/uses io,alloc/uses alloc/'
    reject '/^pub fn tag/s/Option<u64>/Option<usize>/'
    sed '/if i >= args.len()/d' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/trace" 2> "$tmp/reason" || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/reason" && test "$(cat "$tmp/trace")" = ttwuuw || {
        echo 'Expected checked index before the producer and writer' >&2; exit 1;
    }
done
echo 'Exclusive argument passed exact writer effects, both cleanups, 14 refusals and one bounds trap.'
