#!/bin/sh
# Exercise two live handle layouts, tag-only cases and both arm orders.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-enum.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear enum failed ($1)" >&2; exit 1; }

cat > "$tmp/main" <<'MKT'
#[linear]
struct Left { id: u64 }
#[linear]
struct Right { count: usize }
enum Channel { Left(Left), Right(Right), Gone }
fn see_left(x: &Left) -> u64 { x.id }
fn see_right(x: &Right) -> u64 { x.count as u64 }
fn release_left(x: Left) -> u64 { let Left { id } = x; id }
fn release_right(x: Right) -> u64 { let Right { count } = x; count as u64 }
fn watch(c: &Channel) -> u64 {
    match c {
        Channel::Gone => { return 100; }
        Channel::Left(a) => { return see_left(&a); }
        Channel::Right(b) => { return see_right(&b); }
    }
}
struct Failure { code: u64 }
fn result_of(n: u64) -> Result<u64, Failure> {
    if n == 0 { return Err(Failure { code: 100 }); }
    Ok(n)
}
fn inspect(c: &Channel) -> u64 {
    match c {
        Channel::Left(a) => {
            let r: Result<u64, Failure> = result_of(see_left(&a));
            match r {
                Ok(n) => { return n; }
                Err(e) => { return e.code; }
            }
        }
        Channel::Right(b) => {
            let r: Result<u64, Failure> = result_of(see_right(&b));
            match r {
                Ok(n) => { return n; }
                Err(e) => { return e.code; }
            }
        }
        Channel::Gone => { return 100; }
    }
}
fn observe(c: &Channel) -> u64 {
    match c {
        Channel::Left(_) => { return inspect(&c); }
        Channel::Right(_) => { return inspect(&c); }
        Channel::Gone => { return watch(&c); }
    }
}
fn finish(c: Channel) -> u64 {
    match c {
        Channel::Right(b) => { return release_right(b); }
        Channel::Left(a) => { return release_left(a); }
        Channel::Gone => { return 1; }
    }
}
fn first(x: Left) -> u64 {
    let h: Channel = Channel::Left(x);
    let a: u64 = observe(&h);
    let b: u64 = watch(&h);
    let d: u64 = finish(h);
    a + b + d
}
fn second(x: Right) -> u64 {
    let h: Channel = Channel::Right(x);
    let a: u64 = observe(&h);
    let d: u64 = finish(h);
    a + d
}
fn last() -> u64 {
    let h: Channel = Channel::Gone;
    let a: u64 = observe(&h);
    let d: u64 = finish(h);
    a + d
}
fn main() uses io {
    let x: Left = Left { id: 5 };
    let a: u64 = first(x);
    let y: Right = Right { count: 11 };
    let b: u64 = second(y);
    let d: u64 = last();
    print_uint(a + b + d);
}
MKT
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    set -- -std=c11 -pthread -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
    [ "$("$tmp/client")" = 138 ] || fail execution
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
reject outer-binding 's/            match r {/            if true { match r { Ok(_) => { return 0; } Err(_) => { return 0; } } } match r {/'
reject same-arm 's/Ok(n) => { return n; }/Ok(n) => { match r { Ok(_) => { return n; } Err(_) => { return 0; } } }/'
reject discard 's/return release_left(a);/return 0;/'
reject wildcard 's/Left(a) => { return release_left(a);/Left(_) => { return 0;/'
reject double 's/return release_left(a);/let r: u64 = release_left(a); return release_left(a);/'
reject wrong-consumer 's/return release_left(a);/return release_right(a);/'
reject early 's/return release_right(b);/if true { return 0; } return release_right(b);/'
reject borrowed-consume 's/return see_left(\&a);/return release_left(a);/'
reject wrong-read 's/return see_left(\&a);/return see_right(\&a);/'
reject missing '/Right(b) => { return release_right(b); }/d'
reject duplicate 's/Gone => { return 1; }/Left(a) => { return release_left(a); }/'
reject wrong-initializer 's/Channel::Left(x)/Channel::Right(x)/'
reject inactive-payload 's/Channel::Gone;/Channel::Gone(1);/'
reject empty-payload 's/Channel::Left(x)/Channel::Left/'
reject donor-reuse 's/Channel::Left(x);/Channel::Left(x); let r: u64 = release_left(x);/'
reject duplicate-sum 's/let b: u64 = watch(\&h);/let b: u64 = finish(h);/'
reject stale-loan 's/let d: u64 = finish(h);/let d: u64 = finish(h); let q: u64 = watch(\&h);/'
reject leaked-local 's/let d: u64 = finish(h);/let d: u64 = 0;/'
reject leaked-parameter 's/fn finish(c: Channel) -> u64 {/fn finish(c: Channel) -> u64 { return 0;/'
reject scalar-arm 's/Right(Right)/Right(u64)/'
reject copy 's/enum Channel/#[derive(Copy)] enum Channel/'
reject unrelated 's/enum Channel/enum Other { Left(Left), Right(Right), Gone } enum Channel/;s/Channel::Right(x)/Other::Right(x)/'
reject mutable 's/let h: Channel =/let mut h: Channel =/'
reject owning-loan 's/fn observe(c: \&Channel)/fn observe(c: Channel)/'
reject borrow-as-value 's/return watch(\&c);/return finish(c);/'
echo "Linear enums passed three tags, repeated loans and $n refusals."

