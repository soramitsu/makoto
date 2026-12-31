#!/bin/sh
# Private linear resources, both success and early return paths.
set -eu
regular=$1
checked=$2
package=$3
root=$4/iroha_fs
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
compile() {
    "$1" < "$2" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/program"
}
reject() {
    for checker in "$regular" "$checked"; do
        rc=0
        "$checker" < "$tmp/bad" > "$tmp/reject.c" 2>"$tmp/msg" || rc=$?
        if [ "$rc" -ne 1 ] || [ ! -s "$tmp/msg" ]; then
            echo "Expected a linear ownership refusal ($checker, $1), got $rc" >&2
            exit 1
        fi
    done
}

cat > "$tmp/ticket" <<'MKT'
#[linear]
struct Ticket { handle: i64 }
fn issue(code: i64) -> Result<Ticket, i64> {
    if code < 0 { return Err(code); }
    Ok(Ticket { handle: code })
}
fn release(t: Ticket) -> i64 {
    let Ticket { handle } = t;
    handle
}
fn shift(t: Ticket, delta: i64) -> Result<Ticket, i64> {
    let Ticket { handle } = t;
    let next = handle + delta;
    if next < 0 { return Err(next); }
    Ok(Ticket { handle: next })
}
fn observe(t: &Ticket) -> i64 { t.handle }
fn process(x: i64) -> Result<i64, i64> {
    let first: Ticket = match issue(x) {
        Ok(entry) => entry,
        Err(e) => { return Err(e); }
    };
    let read: i64 = observe(&first);
    let other: Ticket = match shift(first, 3) {
        Ok(o) => o,
        Err(e) => { return Err(e); }
    };
    let last: i64 = release(other);
    Ok(last + read)
}
fn maybe_read(t: &Ticket, valid: bool) -> Result<i64, i64> {
    if !valid { return Err(-22); }
    Ok(t.handle)
}
fn checked_close(x: i64, valid: bool) -> Result<i64, i64> {
    let owned: Ticket = match issue(x) {
        Ok(t) => t,
        Err(e) => { return Err(e); }
    };
    let reading: Result<i64, i64> = maybe_read(&owned, valid);
    let n: i64 = match reading {
        Ok(n) => n,
        Err(e) => {
            let _ = release(owned);
            return Err(e);
        }
    };
    let done: i64 = release(owned);
    Ok(n + done)
}
fn main() {
    let success = checked_close(21, true);
    match success { Ok(y) => { assert y == 42; } Err(bad) => { assert false; } }
    let early = checked_close(42, false);
    match early { Ok(y) => { assert false; } Err(bad) => { assert bad == -22; } }
    let ok = process(11);
    match ok { Ok(a) => { assert a == 25; } Err(e) => { assert false; } }
    let fail = process(-1);
    match fail { Ok(a) => { assert false; } Err(e) => { assert e == -1; } }
}
MKT
for compiler in "$regular" "$checked"; do
    compile "$compiler" "$tmp/ticket"
    "$tmp/program"
done
while IFS= read -r edit; do
    sed "$edit" "$tmp/ticket" > "$tmp/bad"
    if cmp -s "$tmp/ticket" "$tmp/bad"; then exit 1; fi
    reject "$edit"
done <<'EDITS'
s/let Ticket { handle } = t;/let ignored = t;/
s/let Ticket { handle } = t;/let Ticket { wrong } = t;/
s/let Ticket { handle } = t;/let Ticket {} = t;/
s/let Ticket { handle } = t;/let Ticket { _ } = t;/
s/let Ticket { handle } = t;/let Ticket { handle: field } = t;/
s/let Ticket { handle } = t;/let Ticket { handle } = t; let twice = t.handle;/
s/let Ticket { handle } = t;/let Ticket { handle } = t; let Ticket { handle } = t;/
s/fn release(t: Ticket)/fn release(t: \&Ticket)/
s/let read: i64 = observe(\&first);/let read: i64 = release(first);/
s/let read: i64 = observe(\&first);/let read: i64 = 0; if true { return Ok(read); }/
s/let read: i64 = observe(\&first);/let copy = first; let read: i64 = observe(\&copy);/
s/let read: i64 = observe(\&first);/let read: i64 = observe(\&first); let second: Ticket = first;/
s/let read: i64 = observe(\&first);/while false decreases 1 { let ignored = release(first); } let read: i64 = 0;/
s/Ok(entry) => entry/Ok(_) => first/
s/Ok(entry) => entry/Ok(entry) => Ticket { handle: 4 }/
s/Ok(entry) => entry/Ok(entry) => { return Err(-1); }/
s/let last: i64 = release(other);/let last: i64 = 0;/
s/let last: i64 = release(other);/let last: i64 = release(other); let second = release(other);/
s/let last: i64 = release(other);/let last: i64 = release(other); let n = observe(\&other);/
s/let last: i64 = release(other);/let last: i64 = release(first);/
s/let last: i64 = release(other);/let last: i64 = release(\&other);/
s/let last: i64 = release(other);/let last = release(other); if false { let n = other.handle; }/
s/let last: i64 = release(other);/let last = release(other); let x = issue(1);/
s/let last: i64 = release(other);/let last = release(other); let x: Result<Ticket, i64> = issue(1);/
s/let last: i64 = release(other);/let last = release(other); let _ = issue(1);/
s/let last: i64 = release(other);/let last = release(other); let x: Ticket = Ticket { handle: 2 };/
s/let last: i64 = release(other);/let last = release(other); match issue(1) { Ok(_) => {} Err(e) => {} }/
s/let last: i64 = release(other);/let last = release(other); let leak = issue(1)?;/
s/let last: i64 = release(other);/let last = release(other); let f = issue(1) == issue(2);/
s/let last: i64 = release(other);/let last = release(other); let t = release(Ticket { handle: 1 });/
s/let _ = release(owned);/let _ = 0;/
s/let _ = release(owned);/let _ = observe(\&owned);/
s/let _ = release(owned);/let _ = release(owned); let again = release(owned);/
s/let _ = release(owned);/let _ = release(owned); let see = observe(\&owned);/
s/let _ = release(owned);/if true { let _ = release(owned); }/
s/let done: i64 = release(owned);/let done: i64 = 0;/
s/shift(first, 3)/shift(first, observe(\&first))/
s/shift(first, 3)/shift(first, process(1)?)/
s/shift(first, 3)/shift(first, if true { 3 } else { 4 })/
s/let read: i64 = observe(\&first);/let read: i64 = process(x)?;/
s/let read: i64 = observe(\&first);/let read: i64 = first.handle; if false { let _ = release(first); }/
EDITS
while IFS= read -r line; do
    { cat "$tmp/ticket"; printf '%s\n' "$line"; } > "$tmp/bad"
    reject "$line"
done <<'MORE'
#[linear] enum Tag { A, B }
#[linear] struct Handle {}
#[linear] struct Handle { a: i64, b: i64 }
#[linear] struct Handle { data: Vec<u8> }
#[linear] struct Handle { view: &[u8] }
#[linear] pub struct Handle { pub token: u64 }
#[linear] #[derive(Copy)] struct Extra { item: i64 }
#[derive(Copy)] struct Wrapper { t: Ticket }
struct Wrapper { t: Ticket }
#[linear] struct Pair { t: Ticket }
fn unused(t: Ticket) {}
fn unused_result(t: Result<Ticket, i64>) {}
fn borrowed(t: &Ticket) { let Ticket { handle } = t; }
fn mut_borrow(t: &mut Ticket) { let Ticket { handle } = t; }
fn second(i: i64, t: Ticket) { let Ticket { handle } = t; }
fn alias(t: Ticket) -> Ticket { t }
fn bad() -> Result<Ticket, u32> { Err(1) }
fn bad() -> Result<Ticket, AllocError> { Err(AllocError {}) }
fn bad() -> Result<i64, Ticket> { Ok(0) }
fn hidden() -> Option<Ticket> { None }
fn array(v: &[Ticket]) {}
fn stash() uses alloc { let v:Vec<Ticket> = vec_new(); }
fn copy(t: &Ticket) -> Result<Ticket, i64> { Ok(t) }
#[linear] struct Strings { data: Vec<u64> }
struct Buffer { bytes: Vec<u8> } #[linear] struct Wrapped { state: Buffer }
#[linear] struct Wrapped { handle: &Ticket }
fn discard() { let _ = issue(0); }
fn implicit() -> Result<i64, i64> { let forged: Ticket = issue(0)?; let _ = release(forged); Ok(1) }
fn duplicate() -> Result<i64, i64> { let x: Ticket = match issue(0) { Ok(t) => t, Err(e) => { return Err(e); } }; let y: Ticket = match issue(1) { Ok(t) => t, Err(e) => { return Err(e); } }; let _ = release(x); let _ = release(y); Ok(0) }
MORE

# Compile both original modules and all companions through the resolver.
"$package" lock "$root" > "$tmp/lock"
"$package" locked "$root" "$tmp/lock" > "$tmp/source"
"$package" source "$root" > "$tmp/raw"
cmp "$tmp/raw" "$tmp/source"
for compiler in "$regular" "$checked"; do
    compile "$compiler" "$tmp/source"
    "$tmp/program"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 86 ]
sed 's/open_dir(\[116\]) forbids Err(0)/open_dir([116]) forbids Err(-5001)/' "$tmp/source" > "$tmp/false"
if cmp -s "$tmp/source" "$tmp/false"; then exit 1; fi
compile "$checked" "$tmp/false"
rc=0
"$tmp/program" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" -eq 101 ]

# A separate external client must use the defining module's open/close
# calls. The invalid relative path cannot reach a filesystem operation.
cat > "$tmp/client" <<'MKT'
mod fs_custody;
mod fs_files;
use fs_files::PrivateDir;
fn probe(path: &[u8]) -> Result<i64, i64> uses fs {
    let d: PrivateDir = match fs_files::open_dir(&path) {
        Ok(v) => v,
        Err(e) => { return Err(e); }
    };
    let status: i64 = fs_files::close_dir(d);
    Ok(status)
}
fn main() uses fs {
    let checked_path = probe(b"relative");
    match checked_path {
        Ok(x) => { assert false; }
        Err(e) => { assert e == -5001; }
    }
}
MKT
sed -n '/^#file fs_custody$/,$p' "$tmp/source" >> "$tmp/client"
for compiler in "$regular" "$checked"; do
    compile "$compiler" "$tmp/client"
    "$tmp/program"
done
while IFS= read -r edit; do
    sed "$edit" "$tmp/client" > "$tmp/bad"
    if cmp -s "$tmp/client" "$tmp/bad"; then exit 1; fi
    reject "$edit"
done <<'CLIENT'
s/let status: i64 = fs_files::close_dir(d);/let status: i64 = 0;/
s/let status: i64 = fs_files::close_dir(d);/let status: i64 = fs_files::close_dir(d); let _ = fs_files::close_dir(d);/
s/fn main() uses fs/fn steal(d: PrivateDir) { let PrivateDir { st } = d; } fn main() uses fs/
s/fn main() uses fs/fn peek(d: \&PrivateDir) -> i64 { d.st.h } fn main() uses fs/
CLIENT
echo 'Iroha filesystem passed 86 proposals, a mutation trap, a client and 74 linear ownership refusal controls.'

