#!/bin/sh
# Linear wrappers may change nominal type on a consuming operation.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-upgrade.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'MKT'
struct Fault { code: u8 }
#[linear]
struct Raw { id: i64 }
#[linear]
struct Ready { id: i64 }
fn fetch(n: i64) -> Result<Raw,Fault> {
    if n < 0 { return Err(Fault { code: 1 }); }
    Ok(Raw { id: n })
}
fn validate(n: i64) -> Result<i64,Fault> {
    if n == 0 { return Err(Fault { code: 2 }); }
    Ok(n)
}
fn activate(x: Raw) -> Result<Ready,Fault> {
    let Raw { id } = x;
    let checked: Result<i64,Fault> = validate(id);
    match checked {
        Ok(number) => Ok(Ready { id: number }),
        Err(e) => Err(e),
    }
}
fn open(n: i64) -> Result<Ready,Fault> {
    let received: Result<Raw,Fault> = fetch(n);
    let raw: Raw = match received {
        Ok(v) => v,
        Err(e) => { return Err(e); }
    };
    let changed: Result<Ready,Fault> = activate(raw);
    changed
}
fn finish(x: Ready) -> i64 {
    let Ready { id } = x;
    id
}
fn inspect(r: &Ready, buf: &mut [u8]) -> i64 {
    if buf.len() > 0 { buf[0] = 5; }
    r.id
}
fn run(n: i64) uses io {
    let active: Result<Ready,Fault> = open(n);
    match active {
        Ok(ticket) => {
            let value: i64 = finish(ticket);
            print_uint(value as u64);
        }
        Err(fault) => print_uint(fault.code as u64),
    }
}
fn main() uses io {
    let local = Ready { id: 6 };
    let mut bytes: [u8; 3] = [0; 3];
    let a: i64 = inspect(&local, &mut bytes);
    let b: i64 = finish(local);
    assert a == b && bytes[0] == 5;
    run(-1);
    run(0);
    run(7);
}
MKT
for tool in "$1" "$2"; do
    "$tool" < "$tmp/main" > "$tmp/main.c"
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$tmp/main.c" -o "$tmp/check"
    [ "$("$tmp/check")" = 127 ] || exit 1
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
reject 's/let b: i64 = finish(local);/let other = finish(local); let b: i64 = finish(local);/'
reject 's/let b: i64 = finish(local);/let b: i64 = finish(local); let c: i64 = inspect(\&local,\&mut bytes);/'
reject 's/let b: i64 = finish(local);/let b: i64 = 6;/'
reject 's/let b: i64 = finish(local);/if a > 2 { return; } let b: i64 = finish(local);/'
reject 's/let b: i64 = finish(local);/let copy: Ready = local; let b: i64 = finish(local);/'
reject 's/let b: i64 = finish(local);/let copy = \&local; let b: i64 = finish(local);/'
reject 's/let local = Ready/let mut local = Ready/'
reject 's/local = Ready/local = Raw/'
reject 's/Ready { id: 6 }/Ready { wrong: 6 }/'
reject 's/let local = Ready/let local: Raw = Ready/'
reject 's/\[0; 3\]/[finish(local) as u8; 3]/'
reject 's/\[0; 3\]/[0; 5]/'
reject 's/Ok(v) => v/Ok(v) => Raw { id: 7 }/'
reject 's/Ok(v) => v/Ok(v) => received/'
reject 's/Err(e) => { return Err(e); }/Err(e) => { return Ok(Raw { id: 0 }); }/'
reject 's/let raw: Raw = match received/let second: Result<Raw,Fault> = received; let raw: Raw = match received/'
reject 's/let raw: Raw = match received/let other: Result<Raw,Fault> = fetch(n); let raw: Raw = match other/'
reject 's/let raw: Raw = match received/let raw: Raw = match fetch(n)/'
reject 's/let changed:/let again: Raw = raw; let changed:/'
reject 's/let changed:/let duplicate: Result<Ready,Fault> = activate(raw); let changed:/'
reject 's/let changed:/match received { Ok(v) => {} Err(e) => {} } let changed:/'
reject 's/let changed:/let leaked: Result<Raw,Fault> = received; let changed:/'
reject 's/^    changed$/    received/'
reject 's/^    changed$/    Err(Fault { code: 7 })/'
reject 's/let changed: Result<Ready,Fault> = activate(raw)/let changed: Result<Raw,Fault> = activate(raw)/'
reject 's/Ok(number) => Ok(Ready { id: number })/Ok(number) => Ok(Raw { id: number })/'
reject 's/Err(e) => Err(e)/Err(e) => Err(checked)/'
reject 's/let value: i64 = finish(ticket);/let value: i64 = finish(ticket); let other: i64 = finish(ticket);/'
reject 's/let value: i64 = finish(ticket);/let value: i64 = 9;/'
reject 's/^    match active/    let dup = active; match active/'
echo "Linear result transfers, both failure paths and $count refusals passed."
