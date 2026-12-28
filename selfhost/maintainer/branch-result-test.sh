#!/bin/sh
# A typed Result initializer may choose one of several copyable values.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-branch-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Result branches failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[derive(Copy)]
struct Span { start: usize, end: usize }
#[derive(Copy)]
struct Fault { code: u8, offset: usize }
#[derive(Copy)]
struct Other { code: u8, offset: usize }
fn get(ok: bool) -> Result<Span, Fault> uses io {
    print_str("G");
    if ok { return Ok(Span { start: 2, end: 8 }); }
    Err(Fault { code: 1, offset: 0 })
}
fn read(ok: bool) -> Result<Span, Fault> uses io {
    print_str("R");
    if ok { return Ok(Span { start: 3, end: 10 }); }
    Err(Fault { code: 2, offset: 1 })
}
fn choose(left: bool, ok: bool) -> usize uses io {
    let value: Result<Span, Fault> = if left {
        get(ok)
    } else {
        read(ok)
    };
    match value {
        Ok(s) => s.end,
        Err(f) => f.offset,
    }
}
fn raw(select: bool) -> usize
    ensures result == 6 || result == 12
{
    let number: Result<usize, Fault> = if select {
        let n: usize = 12;
        Ok(n)
    } else if !select {
        Err(Fault { code: 3, offset: 6 })
    } else {
        return 0;
    };
    match number {
        Ok(v) => v,
        Err(e) => e.offset,
    }
}
fn main() uses io {
    let a: usize = choose(true, true);
    let b: usize = choose(false, true);
    let c: usize = choose(false, false);
    let d: usize = choose(true, false);
    print_uint(a as u64);
    print_uint(b as u64);
    print_uint(c as u64);
    print_uint(d as u64);
    print_uint(raw(true) as u64);
    print_uint(raw(false) as u64);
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
    out=$("$tmp/client") || fail run
    [ "$out" = GRRG81010126 ] || fail "$out"
done
sed 's/result == 6 || result == 12/result == 6/' "$tmp/main" > "$tmp/false"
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
reject nominal-error 's/read(ok: bool) -> Result<Span, Fault>/read(ok: bool) -> Result<Span, Other>/;s/Err(Fault { code: 2/Err(Other { code: 2/'
reject nominal-value 's/let value: Result<Span, Fault>/let value: Result<Other, Fault>/'
reject owned-success '1d'
reject owned-error '3d'
reject plain-success 's/^        get(ok)/        Span { start: 1, end: 2 }/'
reject wrong-constructor 's/^        Ok(n)/        Err(n)/'
reject missing-operand 's/^        read(ok)/        read()/'
reject unbound 's/^        get(ok)/        get(missing)/'
reject impure 's/fn choose(left: bool, ok: bool) -> usize uses io/fn choose(left: bool, ok: bool) -> usize/'
reject bad-predicate 's/if left {/if 3 {/'
reject other-arm-local 's/offset: 6/offset: n/'
echo "Result branches passed both modes, one checked trap and $n refusals."
