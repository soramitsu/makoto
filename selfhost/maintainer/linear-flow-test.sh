#!/bin/sh
# Check consuming calls and earlier exits on each owner path.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-flow.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'MKT'
#[derive(Copy)]
enum Reason { Invalid, Timeout }
#[derive(Copy)]
struct Failure { reason: Reason, status: i64 }
#[derive(Copy)]
struct State { handle: u64, live: bool }
#[linear]
struct Link { state: State }
fn release(c: Link) -> u64 {
    let Link { state } = c;
    state.handle
}
fn discard(c: Link) {
    let x: u64 = release(c);
    assert x > 0;
}
fn peek(c: &Link) -> u64 {
    c.state.handle
}
fn look(id: u64, ok: bool) -> Result<u64,Failure> {
    if !ok { return Err(Failure { reason: Reason::Timeout, status: -1 }); }
    Ok(id)
}
fn open_link(id: u64, early: bool, valid: bool) -> Result<Link,Failure> {
    if id == 0 { return Err(Failure { reason: Reason::Invalid, status: -2 }); }
    let c: Link = Link { state: State { handle: id, live: false } };
    if early { return Ok(c); }
    let checked: Result<u64,Failure> = look(id, valid);
    let new_id: u64 = match checked {
        Ok(n) => n,
        Err(e) => {
            discard(c);
            return Err(e);
        }
    };
    let old_id: u64 = release(c);
    assert old_id == new_id;
    Ok(Link { state: State { handle: new_id, live: true } })
}
fn check_link(c: Link, fail: bool) -> u64 {
    let id: u64 = peek(&c);
    if fail {
        let err: u64 = release(c);
        if err == 3 { return 33; }
        return 1;
    }
    let out: u64 = release(c);
    id + out
}
fn run(id: u64, early: bool, valid: bool, fail: bool) -> u64 {
    let r: Result<Link,Failure> = open_link(id, early, valid);
    let c: Link = match r {
        Ok(entry) => entry,
        Err(e) => {
            return 0;
        }
    };
    let answer: u64 = check_link(c, fail);
    answer
}
fn loop_link(count: u64) -> Result<Link,Failure> {
    let mut n = count;
    while n > 0
        decreases n
    {
        let here: Link = Link { state: State { handle: n, live: true } };
        if n > 1 {
            discard(here);
            n -= 1;
            continue;
        }
        let id: u64 = peek(&here);
        if id == 1 { return Ok(here); }
        discard(here);
        n -= 1;
    }
    Err(Failure { reason: Reason::Invalid, status: -4 })
}
fn forward(id: u64) -> Result<Link,Failure> {
    let linked: Result<Link,Failure> = loop_link(id);
    let selected: Link = match linked {
        Ok(v) => v,
        Err(e) => { return Err(e); }
    };
    let before: u64 = peek(&selected);
    assert before == 1;
    Ok(selected)
}
fn use_loop(n: u64) -> u64 {
    let got: Result<Link,Failure> = forward(n);
    let item: Link = match got {
        Ok(v) => v,
        Err(e) => { return 0; }
    };
    let value: u64 = release(item);
    value
}
fn main() {
    let x: u64 = use_loop(5);
    let y: u64 = use_loop(0);
    assert x == 1 && y == 0;
    let a: u64 = run(4, false, true, false);
    let b: u64 = run(5, false, false, false);
    let c: u64 = run(3, true, false, true);
    let d: u64 = run(3, true, false, false);
    assert a == 8 && b == 0 && c == 33 && d == 6;
}

MKT
for tool in "$1" "$2"; do
    "$tool" < "$tmp/main" > "$tmp/main.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$tmp/main.c" -o "$tmp/check"
    "$tmp/check"
done
regular=$1
checked=$2
count=0
reject(){
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then echo "No change ($1)" >&2;exit 1;fi
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
        if [ "$rc" -ne 1 ] || [ ! -s "$tmp/error" ]; then echo "Missed linear refusal ($1)" >&2;exit 1;fi
    done
    count=$((count+1))
}
reject 's/discard(c);/let seen: u64 = peek(\&c);/'
reject 's/discard(c);/discard(c); discard(c);/'
reject 's/discard(c);/discard(c); let seen: u64 = peek(\&c);/'
reject 's/discard(c);/if valid { discard(c); }/'
reject 's/discard(c);/let c: Link = Link { state: State { handle: 1, live: false } }; discard(c);/'
reject 's/discard(c);/return Err(e); discard(c);/'
reject 's/discard(c);/let maybe: bool = valid \&\& release(c) == 1;/'
reject 's/return Ok(c);/return Err(Failure { reason: Reason::Invalid, status: -2 });/'
reject 's/return Ok(c);/discard(c); return Ok(c);/'
reject 's/return Ok(c);/if valid { return Ok(c); }/'
reject 's/let old_id: u64 = release(c);/let old_id: u64 = peek(\&c);/'
reject 's/let old_id: u64 = release(c);/let old_id: u64 = release(c); discard(c);/'
reject 's/let old_id: u64 = release(c);/let old_id: u64 = release(c); let n: u64 = peek(\&c);/'
reject 's/let checked:/let x: u64 = look(id,valid)?; let checked:/'
reject 's/let old_id:/let hidden = c; let old_id:/'
reject 's/let err: u64 = release(c);/let err: u64 = peek(\&c);/'
reject 's/let err: u64 = release(c);/let err: u64 = release(c); discard(c);/'
reject 's/let err: u64 = release(c);/let err: u64 = release(c); let bad: u64 = peek(\&c);/'
reject 's/        return 1;/        if id != 3 { return 1; }/'
reject 's/let out: u64 = release(c);/let out: u64 = peek(\&c);/'
reject 's/let out: u64 = release(c);/let out: u64 = release(c); discard(c);/'
reject 's/let id: u64 = peek(\&c);/let id: u64 = release(c);/'
reject 's/let answer: u64 = check_link(c, fail);/let answer: u64 = check_link(c, peek(\&c) != 0);/'
reject 's/let answer: u64 = check_link(c, fail);/let answer: u64 = check_link(c, fail); discard(c);/'
reject 's/let answer: u64 = check_link(c, fail);/let answer: u64 = 0;/'
reject 's/            discard(here);/            let seen: u64 = peek(\&here);/'
reject 's/            discard(here);/            discard(here); discard(here);/'
reject 's/            discard(here);/            discard(here); let echo: u64 = peek(\&here);/'
reject 's/            continue;/            if n == 0 { continue; }/'
reject 's/            continue;/            let other: u64 = n;/'
reject 's/if id == 1 { return Ok(here); }/if id == 1 { break; }/'
reject 's/if id == 1 { return Ok(here); }/if id == 1 { continue; }/'
reject 's/if id == 1 { return Ok(here); }/if id == 1 { discard(here); return Ok(here); }/'
reject 's/let before: u64 = peek(\&selected);/let before: u64 = release(selected);/'
reject 's/    Ok(selected)/    Err(Failure { reason: Reason::Invalid, status: -4 })/'
reject 's/struct State { handle: u64, live: bool }/struct State { handle: u64, live: bool, data: Vec<u8> }/'
reject 's/struct Failure { reason:/struct Failure { session: Link, reason:/'
echo "Branch and loop owner transfers, named returns and $count refusals passed."

