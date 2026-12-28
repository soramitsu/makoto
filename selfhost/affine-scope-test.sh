#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-affine-scope.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Affine result scope failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct Failure { kind: u64 }
fn parse(n: u64) -> Result<u64, Failure>
    ensures match result { Ok(x) => x == n + 1, Err(e) => e.kind == 7 }
{
    if n == 0 { return Err(Failure { kind: 7 }); }
    Ok(n + 1)
}
fn choose(flag: bool, n: u64) -> u64 {
    if flag {
        let x: Result<u64, Failure> = parse(n);
        match x {
            Ok(v) => v + 1,
            Err(e) => e.kind,
        }
    } else {
        let x: Result<u64, Failure> = parse(n);
        match x {
            Ok(v) => v + 2,
            Err(e) => e.kind + 1,
        }
    }
}
fn out(flag: bool, n: u64) -> u64 {
    let x: Result<u64, Failure> = parse(n);
    if flag { print_bool_noop(); }
    match x {
        Ok(v) => v,
        Err(e) => e.kind,
    }
}
fn print_bool_noop() {}
fn main() uses io {
    let one: u64 = choose(true, 1);
    let two: u64 = choose(false, 1);
    let failed: u64 = choose(true, 0);
    let other: u64 = choose(false, 0);
    let single: u64 = out(true, 2);
    print_uint(one);
    print_uint(two);
    print_uint(failed);
    print_uint(other);
    print_uint(single);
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
    [ "$("$tmp/client")" = 34783 ] || fail client
done
sed 's/e.kind == 7/e.kind == 8/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed postcondition"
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
reject after-branch 's/if flag { print_bool_noop(); }/if flag { match x { Ok(_) => print_bool_noop(), Err(_) => print_bool_noop(), } }/'
reject repeated 's/if flag { print_bool_noop(); }/match x { Ok(_) => print_bool_noop(), Err(_) => print_bool_noop(), }/'
reject after-alias 's/if flag { print_bool_noop(); }/let prior: Result<u64, Failure> = x;/'
reject capture 's/Err(e) => e.kind,/Err(e) => { let bad = x; e.kind },/'
reject duplicate 's/Ok(v) => v + 2/Ok(v) => { let repeated = x; v + 2 }/'
reject out-of-scope 's/let x: Result<u64, Failure> = parse(n);/let y: Result<u64, Failure> = parse(n);/'
reject loop 's/if flag { print_bool_noop(); }/while flag decreases 1 { match x { Ok(_) => print_bool_noop(), Err(_) => print_bool_noop(), } }/'
reject loop-local 's/if flag { print_bool_noop(); }/while flag decreases 1 { let moved: Result<u64, Failure> = x; }/'
reject incorrect-return 's/Ok(v) => v + 2/Ok(v) => false/'
echo "Affine result scopes passed both modes, one checked trap and $n refusals."
