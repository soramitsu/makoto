#!/bin/sh
# A branch may close an inspected handle before returning an error.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guarded-owner.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Guarded owner failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
struct Fault { code: u8 }
#[linear]
struct Ticket { id: u64 }
fn acquire(n: u64) -> Result<Ticket, Fault> {
    if n == 0 { return Err(Fault { code: 1 }); }
    Ok(Ticket { id: n })
}
fn finish(t: Ticket) -> u64 {
    let Ticket { id } = t;
    id
}
fn inspect(t: &Ticket) -> Result<usize, Fault> {
    if t.id == 1 { return Err(Fault { code: 2 }); }
    Ok(1)
}
fn accepted(t: &Ticket) -> bool { t.id > 2 }
fn open(n: u64, check_id: bool) -> Result<Ticket, Fault> {
    let issued: Result<Ticket, Fault> = acquire(n);
    match issued {
        Err(e) => { return Err(e); }
        Ok(ticket) => {
            let decision: Result<usize, Fault> = inspect(&ticket);
            let mut good: bool = false;
            match decision {
                Ok(count) => { good = count == 1; }
                Err(_) => {}
            }
            if !good {
                let code: u64 = finish(ticket);
                return Err(Fault { code: 2 });
            }
            if check_id {
                let ok: bool = accepted(&ticket);
                if !ok {
                    let code: u64 = finish(ticket);
                    return Err(Fault { code: 3 });
                }
            }
            return Ok(ticket);
        }
    }
}
fn exercise(n: u64, check_id: bool) uses io {
    let got: Result<Ticket, Fault> = open(n, check_id);
    match got {
        Ok(v) => {
            let code: u64 = finish(v);
            print_uint(code);
        }
        Err(e) => print_uint(e.code as u64),
    }
}
fn main() uses io {
    exercise(0, true);
    exercise(1, true);
    exercise(2, true);
    exercise(2, false);
    exercise(4, true);
}
MKT
reject() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then fail "missing mutation $1"; fi
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/output" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
    count=$((count+1))
}
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/generated.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/out"
    [ "$(cat "$tmp/out")" = 12324 ] || fail result
    count=0
    reject 's/let code: u64 = finish(ticket);/let code: u64 = 0;/'
    reject 's/return Err(Fault { code: 3 });/return Ok(ticket);/'
    reject 's/return Err(Fault { code: 3 });/let again: u64 = finish(ticket); return Err(Fault { code: 3 });/'
    reject 's/return Err(Fault { code: 3 });/assert accepted(\&ticket); return Err(Fault { code: 3 });/'
    reject 's/return Err(Fault { code: 3 });/if check_id { return Err(Fault { code: 3 }); }/'
    reject 's/return Err(Fault { code: 3 });//'
    reject 's/return Ok(ticket);/return Err(Fault { code: 5 });/'
    reject 's/return Ok(ticket);/let extra: u64 = finish(ticket); return Ok(ticket);/'
    reject 's/Err(_) => {}/Err(_) => { return Err(Fault { code: 4 }); }/'
    reject 's/Err(_) => {}/Err(_) => { let extra: u64 = finish(ticket); }/'
    reject 's/good = count == 1;/good = count == 1; let extra: u64 = finish(ticket);/'
    reject 's/if check_id {/if check_id { let extra: u64 = finish(ticket);/'
    reject 's/if !ok {/if !ok { let extra: u64 = finish(ticket);/'
    reject '/if !ok {/,/^                }/s/let code: u64 = finish(ticket);/let seen: bool = accepted(\&ticket);/;s/return Err(Fault { code: 3 });/return Ok(ticket);/'
done
echo "Guarded transfer, four return paths and $count refusals passed."
