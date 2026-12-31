#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-payload.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear payload failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod packets;
mod pending;
fn run(src: &[u8]) uses io, alloc {
    let current: Option<pending::Message> = pending::wrap(&src);
    consume(current);
}
fn consume(current: Option<pending::Message>)
    uses io
    ensures match current { Some(old_message) => old_message.data.count > 0, None => true }
{
    match current {
        Some(m) => {
            let seen: usize = pending::amount(&m);
            let value: usize = pending::take(m);
            print_uint(seen as u64);
            print_uint(value as u64);
        }
        None => print_uint(0),
    }
}
fn main() uses io, alloc {
    run(b"abcd");
    run(b"");
    run(b"xyz");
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
#file pending
pub fn wrap(src: &[u8]) -> Option<Message> {
    let made: Option<packets::Data> = packets::build(&src);
    match made {
        Some(x) => Some(Message { data: x }),
        None => None,
    }
}
pub fn amount(msg: &Message) -> usize {
    msg.data.count
}
pub fn take(msg: Message) -> usize {
    let Message { data } = msg;
    if data.ends.len() == 0 { return 0; }
    assert data.bytes.len() == data.count;
    data.ends[0]
}
#spec packets
pub struct Data {
    pub bytes: Vec<u8>,
    pub ends: Vec<usize>,
    pub count: usize,
}
pub fn build(src: &[u8]) -> Option<Data> uses alloc;
#spec pending
#[linear]
pub struct Message { pub data: packets::Data }
pub fn wrap(src: &[u8]) -> Option<Message> uses alloc
    ensures match result { Some(_) => src.len() > 0, None => true };
pub fn amount(msg: &Message) -> usize;
pub fn take(msg: Message) -> usize
    ensures result == msg.data.count;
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
    [ "$("$tmp/client")" = 44033 ] || fail execution
done
for invert in \
    's/ensures result == msg.data.count/ensures result != msg.data.count/' \
    's/old_message.data.count > 0/old_message.data.count == 0/' \
    's/Some(_) => src.len() > 0/Some(_) => src.len() == 0/'
do
    sed "$invert" "$tmp/main" > "$tmp/trap"
    "$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
    link
    rc=0
    "$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
    [ "$rc" -eq 101 ] || fail "missed postcondition"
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
reject copied 's/#\[linear\]/#[derive(Copy)]/'
reject missing-owner 's/^#\[linear\]$//'
reject private 's/pub data: packets::Data/data: packets::Data/'
reject nested-loan 's/pub data: packets::Data/pub data: \&packets::Data/'
reject extra-field 's/pub data: packets::Data/pub data: packets::Data, slot: usize/'
reject unknown 's/pub data: packets::Data/pub data: pending::Data/'
reject unnamed 's/Some(x) => Some(Message/Some(_) => Some(Message/'
reject aliased-return 's/data: x }/data: made }/'
reject missing-member 's/data: x }/ }/'
reject wrong-member 's/data: x }/other: x }/'
reject duplicate-members 's/data: x }/data: x, data: x }/'
reject borrowed-return 's/data: x }/data: \&x }/'
reject borrowed-receiver 's/pending::take(m)/pending::take(\&m)/'
reject borrowed-consume 's/let value: usize = pending::take(m);/let value: usize = pending::amount(\&m);/'
reject bypassed-consume 's/let value: usize = pending::take(m);/if false { return; } let value: usize = pending::take(m);/'
reject double-consume 's/let value: usize = pending::take(m);/let other: usize = pending::take(m); let value: usize = pending::take(m);/'
reject after-move 's/print_uint(seen as u64);/let extra = pending::amount(\&m); print_uint(seen as u64);/'
reject escaped 's/let seen: usize/let copy: pending::Message = m; let seen: usize/'
reject leaking-slot 's/    consume(current);/    return;/'
reject duplicate-slot 's/    consume(current);/    consume(current); consume(current);/'
reject forgotten 's/Some(m) => {/Some(_) => {/'
reject late-read 's/let Message { data } = msg;/let Message { data } = msg; let n: usize = msg.data.count;/'
reject duplicate-owner 's/let Message { data } = msg;/let Message { data } = msg; let Message { data } = msg;/'
reject untouched 's/let Message { data } = msg;/return 0; let Message { data } = msg;/'
reject replace 's/let Message { data } = msg;/let Message { data } = msg; let another: Message = Message { data: data };/'
reject implicit 's/let current: Option<pending::Message> =/let current =/'
reject missing-capability 's/pub fn wrap(src: \&\[u8\]) -> Option<Message> uses alloc/pub fn wrap(src: \&[u8]) -> Option<Message>/'
reject unexpected-option 's/fn run(/fn reassign(x: \&mut Option<pending::Message>) {} fn run(/'
reject hidden-field 's/fn run(/struct Entry { data: Option<pending::Message> } fn run(/'
echo "Public linear payloads passed both modes, three postcondition traps and $n refusals."
