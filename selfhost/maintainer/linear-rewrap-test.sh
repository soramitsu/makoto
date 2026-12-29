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
impl Left { fn peek(&self) -> u64 { self.id } fn close(self) -> u64 { let Left { id } = self; id } }
impl Right { fn peek(&self) -> u64 { self.count as u64 } fn close(self) -> u64 { let Right { count } = self; count as u64 } }
fn release_left(x: Left) -> u64 { let Left { id } = x; id }
fn release_right(x: Right) -> u64 { let Right { count } = x; count as u64 }
fn observe(s: &Option<Result<Left, Right>>) -> u64 {
    let v: u64 = match s {
        Some(Ok(a)) => a.peek(),
        Some(Err(b)) => b.peek(),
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
        Some(r) => {
            let held: Option<Result<Left, Right>> = Some(r);
            if observe(&held) == 7 {
                let done: u64 = close_choice(held);
                return done;
            }
            if true {
                let seen: u64 = observe(&held);
                if seen > 0 { let again: u64 = observe(&held); }
            }
            close_choice(held)
        }
        None => 0,
    }
}
fn direct(s: Holder) -> u64 {
    let Holder { field } = s;
    close_choice(field)
}
fn close_choice(s: Option<Result<Left, Right>>) -> u64
    ensures match s { None => result == 0, Some(_) => result > 0 }
{
    match s {
        Some(r) => match r { Ok(a) => a.close(), Err(b) => b.close(), },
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
    let f: u64 = direct(last);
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
sed 's/None => result == 0/None => result == 1/' "$tmp/main" > "$tmp/wrong"
"$checked" < "$tmp/wrong" > "$tmp/client.c" || fail contract
link
code=0
"$tmp/client" > "$tmp/out" 2> "$tmp/diag" || code=$?
[ "$code" -eq 101 ] || fail "expected a failed postcondition"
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
reject bad-selection 's/held: Option<Result<Left, Right>>/held: Option<Result<Right, Left>>/'
reject bad-projection 's/let held: Option/let held: \&Option/'
reject missing-repack '/let held:/d'
reject rewrap-copy 's/ = Some(r);/ = Some(r); let extra: Option<Result<Left, Right>> = Some(r);/'
reject rewrap-previous 's/ = Some(r);/ = Some(field);/'
reject rewrap-empty 's/ = Some(r);/ = None;/'
reject rewrap-alias 's/if observe(\&held)/let bad: Option<Result<Left, Right>> = held; if observe(\&held)/'
reject ignored-payload 's/Some(r) => {/Some(_) => {/'
reject missing-transfer 's/^            close_choice(held)$/            8/'
reject duplicate-transfer 's/^            close_choice(held)$/            let first: u64 = close_choice(held); close_choice(held)/'
reject branch-bypass 's/return done;/let more: u64 = done;/'
reject branch-drop 's/let done: u64 = close_choice(held);/let done: u64 = 0;/'
reject after-close 's/return done;/return observe(\&held);/'
reject during-close 's/let done: u64 = close_choice(held);/let done: u64 = close_choice(held) + observe(\&held);/'
reject borrowed-close 's/^            close_choice(held)$/            close_choice(\&held)/'
reject transfer-before-drop 's/^    close_choice(field)$/    let consumed: u64 = close_choice(field); close_choice(field)/'
reject empty-end 's/^    close_choice(field)$/    0/'
reject non-exhaustive 's/Err(b) => b.close()/Ok(b) => b.close()/'
reject moved-ignored 's/a.close()/a.peek()/'
reject consuming-loan 's/a.peek()/a.close()/'
sed 's/None => result == 0/None => false, None => result == 0/' "$tmp/main" > "$tmp/bad"
if "$checked" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail contract-arms; fi
grep -q 'unsupported or invalid' "$tmp/diag" || fail contract-diagnostic
n=$((n+1))
reject after-first-arm 's/Some(r) => match r/Some(r) => match other/'
# Two distinct modules export identical names and record layouts.
# Resolve the nominal types and methods of both branches separately.
cat > "$tmp/main" <<'MKT'
mod plain;
mod secure;
#[linear]
struct Device { data: Option<Result<plain::Handle, secure::Handle>> }
fn wrap(n: u64) -> Result<Device, i64> {
    let outcome: Result<plain::Handle,plain::Failure> = plain::open(n);
    match outcome {
        Ok(x) => Ok(Device { data: Some(Ok(x)) }),
        Err(e) => Err(e.code),
    }
}
fn layer(n: u64) -> Result<Device, i64> {
    let outcome: Result<secure::Handle,secure::Failure> = secure::open(n);
    match outcome {
        Ok(x) => Ok(Device { data: Some(Err(x)) }),
        Err(e) => Err(e.code),
    }
}
fn value(io: &Option<Result<plain::Handle, secure::Handle>>) -> u64 {
    match io {
        Some(Ok(c)) => c.count(),
        Some(Err(c)) => c.count(),
        None => 0,
    }
}
fn peek(x: &Device) -> u64 { value(&x.data) }
fn release(io: Option<Result<plain::Handle, secure::Handle>>) -> u64
    ensures match io { None => result == 0, Some(_) => true }
{
    match io {
        Some(t) => match t {
            Ok(p) => p.close(),
            Err(q) => q.close(),
        },
        None => 0,
    }
}
fn dispose(x: Device) -> u64 {
    let Device { data } = x;
    release(data)
}
fn run() -> u64 {
    let x: Device = match wrap(3) { Ok(d) => d, Err(_) => { return 0; } };
    let a: u64 = peek(&x);
    let b: u64 = dispose(x);
    let y: Device = match layer(8) { Ok(d) => d, Err(_) => { return 0; } };
    let c: u64 = peek(&y);
    let d: u64 = dispose(y);
    a + b + c + d
}
fn main() uses io { let output: u64 = run(); print_uint(output); }
#file plain
pub fn open(n: u64) -> Result<Handle,Failure> {
    if n == 0 { return Err(Failure { code: -1 }); }
    Ok(Handle { id: n })
}
impl Handle {
    pub fn count(&self) -> u64 { self.id }
    pub fn close(self) -> u64 { let Handle { id } = self; id }
}
#file secure
pub fn open(n: u64) -> Result<Handle,Failure> {
    if n == 0 { return Err(Failure { code: -2 }); }
    Ok(Handle { id: n })
}
impl Handle {
    pub fn count(&self) -> u64 { self.id }
    pub fn close(self) -> u64 { let Handle { id } = self; id }
}
#spec plain
#[linear]
pub struct Handle { id: u64 }
#[derive(Copy)]
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn count(&self) -> u64;
    pub fn close(self) -> u64;
}
#spec secure
#[linear]
pub struct Handle { id: u64 }
#[derive(Copy)]
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn count(&self) -> u64;
    pub fn close(self) -> u64;
}
MKT
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail qualified-compile
    link
    [ "$("$tmp/client")" = 22 ] || fail qualified-execution
done
reject nominal-move 's/Some(Ok(x))/Some(Err(x))/'
reject unknown-path 's/plain::Handle/absent::Handle/g'
reject crossed-loan 's/fn value(io: \&Option<Result<plain::Handle, secure::Handle>>/fn value(io: \&Option<Result<secure::Handle, plain::Handle>>/'
reject private-field 's/Some(Err(c)) => c.count()/Some(Err(c)) => c.id/'
reject method-ownership 's/Ok(p) => p.close()/Ok(p) => p.count()/'
echo "Rewrapped linear options passed both builds, one contract trap and $n refusals."
