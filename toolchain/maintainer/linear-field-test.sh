#!/bin/sh
# An optional linear handle is either borrowed for the whole arm or
# moved through a private field. A successful return has one new owner.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-field.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear optional field failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[linear]
struct Raw { id: u64 }
#[derive(Copy)]
struct Failure { code: i64 }
#[linear]
struct Owner { slot: Option<Raw> }
fn raw(n: u64) -> Result<Raw,Failure> {
    if n == 0 { return Err(Failure { code: -1 }); }
    Ok(Raw { id: n })
}
fn wrap(n: u64) -> Result<Owner, i64> {
    let r: Result<Raw, Failure> = raw(n);
    match r {
        Ok(l) => Ok(Owner { slot: Some(l) }),
        Err(e) => Err(e.code),
    }
}
fn inspect(r: &Raw) -> u64 { r.id }
fn consume(r: Raw) -> u64 {
    let Raw { id } = r;
    id
}
fn peek(o: &Owner) -> u64 {
    match o.slot {
        Some(l) => inspect(&l),
        None => 0,
    }
}
fn close(o: Owner) -> u64 {
    let Owner { slot } = o;
    match slot {
        Some(l) => consume(l),
        None => 0,
    }
}
fn run(n: u64) -> u64 {
    let x: Owner = match wrap(n) {
        Ok(v) => v,
        Err(e) => { return 0; }
    };
    let a: u64 = peek(&x);
    let b: u64 = close(x);
    return a + b;
}
fn main() uses io {
    let n: u64 = run(21);
    let z: u64 = run(0);
    print_uint(n);
    print_uint(z);
}
MKT
link() {
    set -- -std=c11 -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/main.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/main.c" || fail compile
    link
    [ "$("$tmp/client")" = 420 ] || fail execute
done
n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/diag"; then
            fail "$1"
        fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject public-field 's/slot: Option/pub slot: Option/'
reject borrowed-field 's/slot: Option/slot: \&mut Option/'
reject alias-field 's/slot: Option<Raw>/slot: Option<Raw>, other: Option<Raw>/'
reject dropped-field 's/let Owner { slot } = o;/let Owner { slot } = o; return 0;/'
reject parent-reuse 's/let Owner { slot } = o;/let Owner { slot } = o; let v: u64 = peek(\&o);/'
reject reused-slot 's/Some(l) => consume(l),/Some(l) => { let v: u64 = consume(l); match slot { Some(h) => consume(h), None => v, } }/'
reject dropped-handle 's/Some(l) => consume(l),/Some(_) => 1,/'
reject used-twice 's/Some(l) => consume(l),/Some(l) => { let v: u64 = consume(l); consume(l) }/'
reject ignored-owner 's/Some(l) => consume(l),/Some(l) => inspect(\&l),/'
reject loan-to-move 's/Some(l) => inspect(\&l),/Some(l) => consume(l),/'
reject stale-view 's/Some(l) => consume(l),/Some(l) => { let v: u64 = consume(l); inspect(\&l) }/'
reject owner-twice 's/let b: u64 = close(x);/let b: u64 = close(x); let c: u64 = close(x);/'
reject stale-parent 's/let b: u64 = close(x);/let b: u64 = close(x); let c: u64 = peek(\&x);/'
reject absent-owner 's/slot: Some(l)/slot: None/'
reject forged-owner 's/slot: Some(l)/slot: Some(Raw { id: n })/'
reject wrong-owner 's/slot: Some(l)/slot: Some(n)/'
reject wrong-result 's/Ok(l) => Ok(Owner { slot: Some(l) }),/Ok(l) => Err(0),/'
reject double-return 's/Ok(l) => Ok(Owner { slot: Some(l) }),/Ok(l) => { let v: u64 = consume(l); Ok(Owner { slot: Some(l) }) }/'
reject plain-holder 's/fn main() uses io {/struct Hidden { item: Option<Raw> } fn main() uses io {/'
reject conflicting-label 's/slot: Some(l)/other: Some(l)/'
echo "Linear optional fields passed with $n refusals."

