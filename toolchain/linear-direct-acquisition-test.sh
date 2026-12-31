#!/bin/sh
# Shared linear Results select immutable payload loans. A consuming match
# must close the exact nominal owner once on each arm.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-direct-choice.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear Result check failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod plain;
mod secure;
fn inspect(io: &Result<plain::Handle, secure::Handle>) -> u64 {
    match io {
        Ok(p) => p.count(),
        Err(t) => t.count(),
    }
}
fn view(io: &Result<plain::Handle, secure::Handle>) -> u64 {
    inspect(&io)
}
fn close(io: Result<plain::Handle, secure::Handle>) -> u64 {
    match io {
        Ok(p) => p.close(),
        Err(t) => t.close(),
    }
}
fn first() -> u64 {
    let p: plain::Handle = match plain::open(3) { Ok(x) => x, Err(_) => { return 0; } };
    let io: Result<plain::Handle, secure::Handle> = Ok(p);
    let a: u64 = view(&io);
    let b: u64 = inspect(&io);
    let c: u64 = close(io);
    a + b + c
}
fn second() -> u64 {
    let t: secure::Handle = match secure::open(8) { Ok(y) => y, Err(_) => { return 0; } };
    let io: Result<plain::Handle, secure::Handle> = Err(t);
    let a: u64 = view(&io);
    let c: u64 = close(io);
    a + c
}
fn main() uses io {
    let a: u64 = first();
    let b: u64 = second();
    print_uint(a + b);
}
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
build() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/case.c" -o "$tmp/program"
}
reject() {
    sed "$1" "$tmp/${2:-source}" > "$tmp/mutant"
    if cmp -s "$tmp/${2:-source}" "$tmp/mutant"; then fail "missing $1"; fi
    rc=0
    "$compiler" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "accepted $1"
    n=$((n + 1))
}
cat > "$tmp/reader" <<'MKT'
mod plain;
mod secure;
fn sample(io: &Result<plain::Handle, secure::Handle>, out: &mut [u8]) -> i64
    ensures out.len() == old(out).len()
    ensures -2 <= result && result <= out.len()
{
    let r: i64 = match io {
        Ok(p) => {
            let x: Result<usize, plain::Failure> = p.read(&mut out);
            match x {
                Ok(n) => if n > out.len() { -1 } else { n as i64 },
                Err(e) => e.code,
            }
        }
        Err(t) => {
            let x: Result<usize, secure::Failure> = t.read(&mut out);
            match x {
                Ok(n) => if n > out.len() { -2 } else { n as i64 },
                Err(e) => e.code,
            }
        }
    };
    r
}
fn inspect(io: &Result<plain::Handle, secure::Handle>) -> u64 {
    let mut out: [u8; 1] = [0u8;1];
    let got: i64 = sample(&io, &mut out);
    assert got == 1;
    out[0] as u64
}
fn view(io: &Result<plain::Handle, secure::Handle>) -> u64 {
    inspect(&io)
}
fn close(io: Result<plain::Handle, secure::Handle>) -> u64 {
    match io {
        Ok(p) => p.close(),
        Err(t) => t.close(),
    }
}
fn first() -> u64 {
    let p: plain::Handle = match plain::open(3) { Ok(x) => x, Err(_) => { return 0; } };
    let io: Result<plain::Handle, secure::Handle> = Ok(p);
    let a: u64 = view(&io);
    let b: u64 = inspect(&io);
    let c: u64 = close(io);
    a + b + c
}
fn second() -> u64 {
    let t: secure::Handle = match secure::open(8) { Ok(y) => y, Err(_) => { return 0; } };
    let io: Result<plain::Handle, secure::Handle> = Err(t);
    let a: u64 = view(&io);
    let c: u64 = close(io);
    a + c
}
fn main() uses io {
    let a: u64 = first();
    let b: u64 = second();
    print_uint(a + b);
}
#file plain
pub fn open(n: u64) -> Result<Handle,Failure> {
    if n == 0 { return Err(Failure { code: -1 }); }
    Ok(Handle { id: n })
}
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure> {
        if out.len() == 0 { return Err(Failure { code: -1 }); }
        out[0] = self.id as u8;
        Ok(1)
    }
    pub fn close(self) -> u64 { let Handle { id } = self; id }
}
#file secure
pub fn open(n: u64) -> Result<Handle,Failure> {
    if n == 0 { return Err(Failure { code: -2 }); }
    Ok(Handle { id: n })
}
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure> {
        if out.len() == 0 { return Err(Failure { code: -1 }); }
        out[0] = self.id as u8;
        Ok(1)
    }
    pub fn close(self) -> u64 { let Handle { id } = self; id }
}
#spec plain
#[linear]
pub struct Handle { id: u64 }
#[derive(Copy)]
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure>;
    pub fn close(self) -> u64;
}
#spec secure
#[linear]
pub struct Handle { id: u64 }
#[derive(Copy)]
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure>;
    pub fn close(self) -> u64;
}
MKT
cat > "$tmp/scoped" <<'MKT'
mod plain;
mod secure;
fn sample(io: &Result<plain::Handle, secure::Handle>, out: &mut [u8]) -> i64
    ensures out.len() == old(out).len()
    ensures -2 <= result && result <= out.len()
{
    let r: i64 = match io {
        Ok(p) => {
            let x: Result<usize, plain::Failure> = p.read(&mut out);
            match x {
                Ok(n) => if n > out.len() { -1 } else { n as i64 },
                Err(e) => e.code,
            }
        }
        Err(t) => {
            let x: Result<usize, secure::Failure> = t.read(&mut out);
            match x {
                Ok(n) => if n > out.len() { -2 } else { n as i64 },
                Err(e) => e.code,
            }
        }
    };
    r
}
fn inspect(io: &Result<plain::Handle, secure::Handle>) -> u64 {
    let mut out: [u8; 1] = [0u8;1];
    let got: i64 = sample(&io, &mut out);
    assert got == 1;
    out[0] as u64
}
fn view(io: &Result<plain::Handle, secure::Handle>) -> u64 {
    inspect(&io)
}
fn close(io: Result<plain::Handle, secure::Handle>) -> u64 {
    match io {
        Ok(p) => p.close(),
        Err(t) => t.close(),
    }
}
fn convert(a: plain::Failure) -> i64 { a.code }
fn map_error(e: secure::Failure) -> i64 { e.code }
fn run(tls: bool, n: u64) -> u64 {
    if tls {
        let opened = secure::open(n);
        let t = match opened {
            Ok(y) => y,
            Err(e) => {
                let code = map_error(e);
                return 0;
            }
        };
        let io: Result<plain::Handle, secure::Handle> = Err(t);
        let a: u64 = view(&io);
        let c: u64 = close(io);
        return a + c;
    }
    let opened = plain::open(n);
    let p = match opened {
        Ok(x) => x,
        Err(e) => {
            let code = convert(e);
            return 0;
        }
    };
    let io: Result<plain::Handle, secure::Handle> = Ok(p);
    let a: u64 = view(&io);
    let b: u64 = inspect(&io);
    let c: u64 = close(io);
    a + b + c
}
fn main() uses io {
    let a: u64 = run(false, 3);
    let b: u64 = run(true, 8);
    assert run(true, 0) == 0 && run(false, 0) == 0;
    print_uint(a + b);
}
#file plain
pub fn open(n: u64) -> Result<Handle,Failure> {
    if n == 0 { return Err(Failure { code: -1 }); }
    Ok(Handle { id: n })
}
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure> {
        if out.len() == 0 { return Err(Failure { code: -1 }); }
        out[0] = self.id as u8;
        Ok(1)
    }
    pub fn close(self) -> u64 { let Handle { id } = self; id }
}
#file secure
pub fn open(n: u64) -> Result<Handle,Failure> {
    if n == 0 { return Err(Failure { code: -2 }); }
    Ok(Handle { id: n })
}
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure> {
        if out.len() == 0 { return Err(Failure { code: -1 }); }
        out[0] = self.id as u8;
        Ok(1)
    }
    pub fn close(self) -> u64 { let Handle { id } = self; id }
}
#spec plain
#[linear]
pub struct Handle { id: u64 }
#[derive(Copy)]
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure>;
    pub fn close(self) -> u64;
}
#spec secure
#[linear]
pub struct Handle { id: u64 }
#[derive(Copy)]
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure>;
    pub fn close(self) -> u64;
}
MKT
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/source" > "$tmp/case.c"
    build
    [ "$("$tmp/program")" = 25 ] || fail output
    "$compiler" < "$tmp/reader" > "$tmp/case.c"
    build
    [ "$("$tmp/program")" = 25 ] || fail 'nested reader'
    "$compiler" < "$tmp/scoped" > "$tmp/case.c"
    build
    [ "$("$tmp/program")" = 25 ] || fail 'inferred acquisition'
    n=0
    while IFS= read -r change; do
        reject "$change"
    done <<'CHANGES'
s/= Ok(p);/= Err(p);/
s/= Err(t);/= Ok(t);/
s/= Ok(p);/= Ok(\&p);/
s/= Ok(p);/= Ok(p, p);/
s/= Err(t);/= Err(t); let leaked: u64 = t.count();/
s/= Ok(p);/= Ok(p); let leaked: u64 = p.close();/
s/let io: Result/let mut io: Result/
s/let io: Result/let io: \&Result/
s/fn inspect(io: \&Result/fn inspect(io: \&mut Result/
s/fn inspect(io: \&Result<plain::Handle, secure::Handle>/fn inspect(io: \&Result<secure::Handle, plain::Handle>/
s/fn inspect(io: \&Result<plain::Handle, secure::Handle>/fn inspect(io: \&Option<Result<plain::Handle, secure::Handle>>/
s/Ok(p) => p.count()/Ok(p) => p.close()/
s/Err(t) => t.count()/Err(t) => t.close()/
s/Err(t) => t.count()/Err(t) => t.id/
s/Ok(p) => p.close()/Ok(p) => p.count()/
s/Ok(p) => p.close()/Ok(_) => 0/
s/Err(t) => t.close()/Ok(t) => t.close()/
s/Err(t) => t.close()/Err(t) => { t.close() }/
s/= close(io);/= close(\&io);/
s/= close(io);/= close(io); let again: u64 = close(io);/
s/= close(io);/= close(io); let after: u64 = inspect(\&io);/
s/= close(io);/= 0;/
s/= close(io);/= inspect(\&io);/
s/= view(\&io);/= view(io);/
s/= view(\&io);/= view(\&mut io);/
s/= view(\&io);/= view(\&io); return 0;/
s/= view(\&io);/= view(\&io); let copy: Result<plain::Handle, secure::Handle> = io;/
s/= view(\&io);/= view(\&io); let borrowed: \&Result<plain::Handle, secure::Handle> = \&io;/
CHANGES
    reject 's/let opened =/let mut opened =/' scoped
    reject 's/let t = match opened/let t = match missing/' scoped
    reject 's/let t = match opened/let lost = opened; let t = match opened/' scoped
    reject 's/let io: Result/let copy = opened; let io: Result/' scoped
    reject 's/let io: Result/return 0; let io: Result/' scoped
    reject 's/let code = convert(e)/let code = map_error(e)/' scoped
    reject 's/let code = convert(e)/let code = convert(e); let ignored = convert(e)/' scoped
    reject 's/= Err(t);/= Ok(t);/' scoped
    reject 's/= Ok(p);/= Ok(p); let extra = p.count();/' scoped
done
reject 's/fn close(io: Result<plain::Handle, secure::Handle>) -> u64 {/fn close(io: Result<plain::Handle, secure::Handle>) -> u64 requires match io { Some(_) => true, None => false } {/'
reject 's/fn inspect(io: \&Result<plain::Handle, secure::Handle>) -> u64 {/fn inspect(io: \&Result<plain::Handle, secure::Handle>) -> u64 requires match io { Some(_) => true, None => false } {/'
echo "Both linear Result variants, inferred acquisitions, shared reads, consuming matches and $n refusal cases passed."
