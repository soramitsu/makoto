#!/bin/sh
# Both calls use the same exclusive counter, but their lifetimes end
# in order. A failure in either call returns before any later operand.
set -eu
ulimit -c 0
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-paired-guard.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn left(trace: &mut [u8], ok: bool) -> Option<usize> uses io {
    print_str("L");
    trace[0] += 1;
    if !ok { return None; }
    trace[1] = 3;
    Some(9)
}
fn right(trace: &mut [u8], ok: bool, same: bool) -> Option<usize> uses io {
    print_str("R");
    trace[0] += 1;
    if trace[1] != 3 { return None; }
    trace[1] = 0;
    if !ok { return None; }
    if same { return Some(9); }
    Some(0)
}
fn identity(v: bool) -> bool { v }
fn pair(trace: &mut [u8], skip: bool, a: bool, b: bool, same: bool, pos: usize) -> Option<bool> uses io,alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,1);
    if skip || left(&mut trace,a)? != right(&mut trace,b,same)? || scratch[pos] == 0 {
        return Some(true);
    }
    Some(false)
}
fn main() -> u8 uses io,alloc {
    let mut hits: [u8;2] = [0;2];
    if pair(&mut hits,true,false,false,false,1) != Some(true) || hits[0] != 0 { return 1; }
    if pair(&mut hits,false,false,true,true,1) != None || hits[0] != 1 { return 2; }
    if pair(&mut hits,false,true,false,true,1) != None || hits[0] != 3 { return 3; }
    if pair(&mut hits,false,true,true,false,1) != Some(true) || hits[0] != 5 { return 4; }
    if pair(&mut hits,false,true,true,true,0) != Some(false) || hits[0] != 7 { return 5; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/client" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = LLRLRLR
    awk '
        / = f_[0-9]+_(left|right)\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 != "free(v_scratch.data);") exit 1
            if (getline <= 0 || $0 != "return (m_opt_bool ){0};}") exit 1
            paths++
        }
        END { if (paths != 2) exit 1 }
    ' "$tmp/client.c" || { echo 'Missing cleanup for a failed operand' >&2; exit 1; }
    reject 's/trace,a)?/trace,a)??/'
    reject 's/trace,a)?/trace,a)/'
    reject 's/trace,b,same)?/trace,b,same)??/'
    reject 's/trace,b,same)?/trace,b,same)/'
    reject 's/trace,b,same)?/trace,b,same)? + 1/'
    reject 's/left(\&mut trace/left(\&trace/'
    reject 's/right(\&mut trace/right(\&trace/'
    reject '/^fn right/s/Option<usize>/Option<u64>/'
    reject 's/if skip || left/if skip || identity(left/;s/trace,b,same)? ||/trace,b,same)?) ||/'
    reject 's/if skip || left/let side = left/;s/trace,b,same)? ||/trace,b,same)?; if side ||/'
    reject '/^fn pair/s/ uses io,alloc/ uses io/'
    reject 's/!= right/!= missing/'
    sed 's/hits,false,true,true,true,0/hits,false,true,true,true,1/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/client" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo 'Expected selected guard bounds trap' >&2; exit 1;
    }
done
echo 'Two scalar calls passed ordered effects, both cleanup paths, twelve refusals and a bounds trap.'

