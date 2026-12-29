#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-choice.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear choices failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[linear]
struct Left { id: u64 }
#[linear]
struct Right { count: usize }
#[linear]
struct Holder { field: Option<Result<Left, Right>> }
#[derive(Copy)]
struct Error { status: i64 }
fn left(n: u64) -> Result<Left, Error> {
    if n == 0 { return Err(Error { status: -3 }); }
    Ok(Left { id: n })
}
fn right(n: usize) -> Result<Right, Error> {
    if n == 0 { return Err(Error { status: -4 }); }
    Ok(Right { count: n })
}
fn wrap_left(n: u64) -> Result<Holder, i64> {
    let source: Result<Left, Error> = left(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Ok(x)) }),
        Err(e) => Err(e.status),
    }
}
fn wrap_right(n: usize) -> Result<Holder, i64> {
    let source: Result<Right, Error> = right(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Err(x)) }),
        Err(e) => Err(e.status),
    }
}
fn empty() -> Result<Holder, i64> {
    Ok(Holder { field: None })
}
fn see_left(x: &Left) -> u64 { x.id }
fn see_right(x: &Right) -> u64 { x.count as u64 }
fn release_left(x: Left) -> u64 { let Left { id } = x; id }
fn release_right(x: Right) -> u64 { let Right { count } = x; count as u64 }
fn observe(s: &Option<Result<Left, Right>>) -> u64 {
    let v: u64 = match s {
        Some(Ok(a)) => see_left(&a),
        Some(Err(b)) => see_right(&b),
        None => 0,
    };
    v
}
fn count(s: &Holder) -> u64 {
    match s.field {
        Some(_) => observe(&s.field),
        None => 0,
    }
}
fn close(s: Holder) -> u64 {
    let Holder { field } = s;
    match field {
        Some(Ok(a)) => release_left(a),
        Some(Err(b)) => release_right(b),
        None => 0,
    }
}
fn demo() -> u64 {
    let first: Holder = match wrap_left(4u64) { Ok(t) => t, Err(_) => { return 0; } };
    let a: u64 = count(&first);
    let b: u64 = close(first);
    let second: Holder = match wrap_right(7usize) { Ok(t) => t, Err(_) => { return 0; } };
    let c: u64 = count(&second);
    let d: u64 = close(second);
    let last: Holder = match empty() { Ok(t) => t, Err(_) => { return 0; } };
    let e: u64 = count(&last);
    let f: u64 = close(last);
    a + b + c + d + e + f
}
fn main() uses io { let answer: u64 = demo(); print_uint(answer); }
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    [ "$("$tmp/client")" = 22 ] || fail execution
done
sed '/Some(Ok(a)) => release_left(a),/c\
        Some(r) => match r { Ok(a) => release_left(a), Err(b) => release_right(b), },
        /Some(Err(b)) => release_right(b),/d' "$tmp/main" > "$tmp/nested"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/nested" > "$tmp/client.c" || fail nested
    link
    [ "$("$tmp/client")" = 22 ] || fail nested-consumption
done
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
reject wrong-arm 's/field: Some(Ok(x))/field: Some(Err(x))/'
reject wrong-error 's/field: Some(Err(x))/field: Some(Ok(x))/'
reject wrong-var 's/field: Some(Err(x))/field: Some(Err(n))/'
reject nested-option 's/field: Some(Ok(x))/field: Some(Some(x))/'
reject drop 's/field: Some(Ok(x))/field: None/'
reject copy 's/field: Option/field: \&Option/'
reject public-field 's/field: Option/pub field: Option/'
reject missing-element 's/Result<Left, Right>/Result<Left>/'
reject scalar-element 's/Result<Left, Right>/Result<u8, Right>/'
reject owned-element 's/Result<Left, Right>/Result<Left, Error>/'
reject mutating 's/\&Option<Result/\&mut Option<Result/'
reject duplicated 's/Some(Ok(a)) => release_left(a)/Some(Err(a)) => release_left(a)/'
reject crossed 's/Some(Ok(a)) => release_left(a)/Some(Ok(a)) => release_right(a)/'
reject leaked 's/Some(Ok(a)) => release_left(a)/Some(Ok(_)) => 1/'
reject leaked-error 's/Some(Err(b)) => release_right(b)/Some(Err(_)) => 2/'
reject partial-coverage '/Some(Err(b)) => release_right(b)/d'
reject early-return 's/let Holder { field } = s;/let Holder { field } = s; return 0;/'
reject reuse 's/let Holder { field } = s;/let Holder { field } = s; let seen: u64 = count(\&s);/'
reject double 's/Some(Err(b)) => release_right(b),/Some(Err(b)) => { let n: u64 = release_right(b); release_right(b) }/'
reject borrowed-left 's/Some(Ok(a)) => see_left(\&a)/Some(Ok(a)) => release_left(a)/'
reject borrowed-right 's/Some(Err(b)) => see_right(\&b)/Some(Err(b)) => release_right(b)/'
reject transposed 's/s: \&Option<Result<Left, Right>>/s: \&Option<Result<Right, Left>>/'
reject borrowed-escape 's/Some(_) => observe(\&s.field)/Some(_) => { let p: Option<Result<Left, Right>> = s.field; observe(\&p) }/'
reject wrong-call 's/observe(\&s.field)/observe(s.field)/'
reject non-linear-wrapper 's/fn main()/struct Bad { x: Option<Result<Left, Right>> } fn main()/'
echo "Linear choices passed with $n refusals."

