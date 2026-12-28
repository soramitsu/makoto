#!/bin/sh
# Matching a linear success and a scalar affine error must transfer
# each record once. Reusing a name in an independent match is safe.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-failure.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear Result check failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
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
fn convert(a: plain::Failure) -> u64 { (-a.code) as u64 }
fn map_error(e: secure::Failure) -> u64 { (-e.code) as u64 }
fn run(tls: bool, n: u64) -> u64 {
    if tls {
        let opened = secure::open(n);
        let t = match opened {
            Ok(y) => y,
            Err(e) => {
                let code = map_error(e);
                return code;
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
            return code;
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
    let first_error = run(true, 0);
    let second_error = run(false, 0);
    assert first_error == 2 && second_error == 1;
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
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure>;
    pub fn close(self) -> u64;
}
#spec secure
#[linear]
pub struct Handle { id: u64 }
pub struct Failure { pub code: i64 }
pub fn open(n: u64) -> Result<Handle,Failure>;
impl Handle {
    pub fn read(&self, out: &mut [u8]) -> Result<usize, Failure>;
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
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/source" > "$tmp/case.c"
    build
    [ "$("$tmp/program")" = 25 ] || fail output
    n=0
    while IFS= read -r change; do
        reject "$change"
    done <<'CHANGES'
s/= convert(e);/= map_error(e);/
s/= map_error(e);/= convert(e);/
s/= convert(e);/= convert(e); let again = convert(e);/
s/return code;/return convert(e);/
s/return code;/return map_error(e);/
s/return code;/return (-e.code) as u64;/
s/= map_error(e);/= map_error(\&e);/
s/= convert(e);/= convert(e, e);/
s/let code = map_error(e);/let copy = e; let code = map_error(e);/
s/let code = convert(e);/let code = convert(e); let moved = e;/
s/let io: Result/let after = e.code; let io: Result/
s/let io: Result/let after = opened; let io: Result/
s/Err(e) => {/Err(_) => {/
CHANGES
done
echo "Independent affine error conversions passed both paths and $n refusals in both modes."
