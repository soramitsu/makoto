#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-holder-transfer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear handover failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod packets;
#[linear]
pub struct Message { pub data: packets::Data }
#[derive(Copy)]
struct Counter { total: usize }
#[derive(Copy)]
struct Flags { plus: bool }
struct Response { body: Vec<u8> }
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
fn wrap_left(n: u64) -> Result<Holder, Error> {
    let source: Result<Left, Error> = left(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Ok(x)) }),
        Err(e) => Err(Error { status: e.status }),
    }
}
fn wrap_right(n: usize) -> Result<Holder, Error> {
    let source: Result<Right, Error> = right(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Err(x)) }),
        Err(e) => Err(Error { status: e.status }),
    }
}
fn empty() -> Result<Holder, Error> {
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
#[linear]
struct Changed { stream: Option<Result<Left, Right>> }
fn shutdown(state: Option<Result<Left, Right>>) -> u64 {
    match state {
        Some(Ok(a)) => release_left(a),
        Some(Err(b)) => release_right(b),
        None => 0,
    }
}
fn upgrade(s: Holder, st: &mut Counter, msg: Message, response: Response, flags: &Flags) -> Option<Changed>
    uses alloc
    ensures match s.field { None => match result { Some(_) => false, None => true }, Some(_) => true }
{
    let Message { data } = msg;
    let Holder { field } = s;
    match field {
        Some(t) => {
            let held: Option<Result<Left, Right>> = Some(t);
            let ok: bool = observe(&held) > 0;
            if !flags.plus || !ok {
                let closed: u64 = shutdown(held);
                return None;
            }
            st.total = st.total + data.count + response.body.len();
            Some(Changed { stream: held })
        }
        None => None,
    }
}
fn finish(s: Changed) -> u64 {
    let Changed { stream } = s;
    shutdown(stream)
}
fn inspect(result0: Option<Changed>) uses io {
    match result0 {
        Some(v) => {
            let n: u64 = finish(v);
            print_uint(n);
        }
        None => print_uint(0),
    }
}
fn run(src: &[u8]) uses io, alloc {
    let current: Option<Message> = wrap(&src);
    match current {
        Some(m) => {
            let seen: usize = amount(&m);
            let flags: Flags = Flags { plus: seen % 2 == 0 };
            let mut st: Counter = Counter { total: 0 };
            let mut payload: Vec<u8> = vec_new();
            let ok: bool = vec_try_reserve(&mut payload, 1);
            assert ok;
            vec_push(&mut payload, 88);
            let response: Response = Response { body: payload };
            let outcome: Result<Holder, Error> = wrap_left(seen as u64);
            let channel: Holder = match outcome {
                Ok(h) => h,
                Err(_) => { let nbad: usize = take(m); return; }
            };
            let changed: Option<Changed> = upgrade(channel, &mut st, m, response, &flags);
            inspect(changed);
            print_uint(st.total as u64);
        }
        None => print_uint(0),
    }
}
fn main() uses io, alloc {
    run(b"abcd");
    run(b"");
    run(b"xyz");
}
fn wrap(src: &[u8]) -> Option<Message> uses alloc {
    let made: Option<packets::Data> = packets::build(&src);
    match made {
        Some(x) => Some(Message { data: x }),
        None => None,
    }
}
fn amount(msg: &Message) -> usize {
    msg.data.count
}
fn take(msg: Message) -> usize {
    let Message { data } = msg;
    if data.ends.len() == 0 { return 0; }
    assert data.bytes.len() == data.count;
    data.ends[0]
}
#file packets
pub fn build(src: &[u8]) -> Option<Data> {
    if src.len() == 0 { return None; }
    let mut bytes: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut bytes, src.len());
    if !ok { return None; }
    vec_extend_from_slice(&mut bytes, &src);
    let mut ends: Vec<usize> = vec_new();
    let room = vec_try_reserve(&mut ends, 1);
    if !room { return None; }
    vec_push(&mut ends, src.len());
    Some(Data { bytes: bytes, ends: ends, count: src.len() })
}
#spec packets
pub struct Data {
    pub bytes: Vec<u8>,
    pub ends: Vec<usize>,
    pub count: usize,
}
pub fn build(src: &[u8]) -> Option<Data> uses alloc;

MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
sed 's/wrap_left(seen as u64)/wrap_right(seen)/' "$tmp/main" > "$tmp/right"
sed 's/wrap_left(seen as u64)/empty()/' "$tmp/main" > "$tmp/empty"
sed 's/wrap_left(seen as u64)/wrap_left(0)/' "$tmp/main" > "$tmp/failure"
sed 's/stream/field/g' "$tmp/main" > "$tmp/reused-label"
for tool in "$regular" "$checked"; do
    for path in main right empty failure reused-label; do
        expected=45000
        if [ "$path" = empty ]; then expected=00000; fi
        if [ "$path" = failure ]; then expected=0; fi
        "$tool" < "$tmp/$path" > "$tmp/client.c" || fail "compile $path"
        link
        [ "$("$tmp/client")" = "$expected" ] || fail "execution $path"
    done
done
sed 's/None => true }, Some(_) => true/None => false }, Some(_) => true/' "$tmp/empty" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed postcondition"
n=0
reject() {
    input="${3:-main}"
    sed "$2" "$tmp/$input" > "$tmp/bad"
    if cmp -s "$tmp/$input" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject wrong-packet 's/let Message { data } = msg;/let Message { data } = s;/'
reject wrong-holder 's/let Holder { field } = s;/let Holder { field } = msg;/'
reject delayed 's/let Holder { field } = s;/if !flags.plus { return None; } let Holder { field } = s;/'
reject preceding 's/let Message { data } = msg;/if false { return None; } let Message { data } = msg;/'
reject skipped 's/let Holder { field } = s;/return None; let Holder { field } = s;/'
reject early 's/let ok: bool = observe/if !flags.plus { return None; } let ok: bool = observe/'
reject missing 's/let closed: u64 = shutdown(held);/let closed: u64 = 0;/'
reject repeated 's/let closed: u64 = shutdown(held);/let a: u64 = shutdown(held); let closed: u64 = shutdown(held);/'
reject rewrapped 's/stream: held/stream: Some(t)/'
reject wrong 's/stream: held/field: held/'
reject unknown 's/stream: held/stream: other/'
reject raw 's/stream: held/stream: t/'
reject borrowed 's/stream: held/stream: \&held/'
reject erased 's/stream: held/stream: None/'
reject not-retained 's/Some(Changed { stream: held })/None/'
reject double-release 's/Some(Changed { stream: held })/let bad: u64 = shutdown(held); Some(Changed { stream: held })/'
reject exit-release 's/return None;$/return Some(Changed { stream: held });/'
reject receiver-alias 's/upgrade(channel, \&mut st/upgrade(\&channel, \&mut st/'
reject request-alias 's/\&mut st, m, response/\&mut st, \&m, response/'
reject discarded '/^            inspect(changed);/d'
reject twice 's/inspect(changed);/inspect(changed); inspect(changed);/'
reject late-packet 's/inspect(changed);/inspect(changed); let bad: usize = take(m);/'
reject late-response 's/inspect(changed);/inspect(changed); let bad: usize = response.body.len();/'
reject late-channel 's/inspect(changed);/inspect(changed); let bad = upgrade(channel, \&mut st, m, response, \&flags);/'
reject duplicated-field 's/stream: held/stream: held, stream: held/'
reject label-value 's/field: held/field: field/' reused-label
reject label-borrow 's/field: held/field: \&field/' reused-label
reject label-extra 's/field: held/field: held, field: held/' reused-label
reject label-use 's/let ok: bool = observe(\&held)/let ok: bool = observe(\&field)/' reused-label
echo "Linear handovers passed both modes, five paths, one checked trap and $n refusals."

