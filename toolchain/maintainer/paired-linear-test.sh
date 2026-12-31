#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-coupled.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Paired transfer failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod packets;
#[linear]
pub struct Message { pub data: packets::Data }
#[derive(Copy)]
struct Router { base: usize }
#[derive(Copy)]
struct Counter { total: usize }
#[derive(Copy)]
struct Flags { plus: bool }
struct Response { body: Vec<u8> }
fn send(router: &Router, st: &mut Counter, msg: Message, response: Response, flags: &Flags) -> usize
    uses alloc
    ensures result == msg.data.count + response.body.len()
    ensures st.total == old(st).total + result
{
    let Message { data } = msg;
    let n: usize = data.count + response.body.len();
    if flags.plus && router.base > 0 {
        st.total = st.total + n;
        return n;
    }
    st.total = st.total + n;
    n
}
fn run(src: &[u8]) uses io, alloc {
    let current: Option<Message> = wrap(&src);
    match current {
        Some(m) => {
            let seen: usize = amount(&m);
            let router: Router = Router { base: seen % 2 };
            let flags: Flags = Flags { plus: true };
            let mut st: Counter = Counter { total: 0 };
            let mut payload: Vec<u8> = vec_new();
            let ok: bool = vec_try_reserve(&mut payload, 1);
            assert ok;
            vec_push(&mut payload, 88);
            let response: Response = Response { body: payload };
            let value: usize = send(&router, &mut st, m, response, &flags);
            assert st.total == value;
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
sed 's/^fn send(router: \&Router,/impl Router { fn send(\&self,/; s/router.base/self.base/; s/^fn run(/} fn run(/; s/send(\&router, \&mut st/router.send(\&mut st/' "$tmp/main" > "$tmp/method"
for source in main method; do
    for tool in "$regular" "$checked"; do
        "$tool" < "$tmp/$source" > "$tmp/client.c" || fail "compile $source"
        link
        [ "$("$tmp/client")" = 45034 ] || fail "execution $source"
    done
done
sed 's/ensures result == msg.data.count/ensures result != msg.data.count/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed postcondition"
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
reject dropped 's/let value: usize = send(.*);/let value: usize = 0;/'
reject after-payload 's/assert st.total == value;/let after = amount(\&m);/'
reject after-response 's/assert st.total == value;/let after: usize = response.body.len();/'
reject duplicate 's/assert st.total == value;/let again: usize = send(\&router, \&mut st, m, response, \&flags);/'
reject borrowed-payload 's/\&mut st, m, response/\&mut st, \&m, response/'
reject borrowed-response 's/\&mut st, m, response/\&mut st, m, \&response/'
reject hidden-response 's/\&mut st, m, response/\&mut st, m, Response { body: vec_new() }/'
reject interchanged 's/\&mut st, m, response/\&mut st, response, m/'
reject duplicate-payload 's/\&mut st, m, response/\&mut st, m, m/'
reject conditional 's/let value: usize = send(.*);/if true { & } let value: usize = 0;/'
reject bypassed 's/let value: usize = send/if true { return; } let value: usize = send/'
reject early 's/let Message { data } = msg;/if flags.plus { return 0; } let Message { data } = msg;/'
reject read-released 's/let n: usize = data.count/let n: usize = msg.data.count/'
reject mutable-alias 's/flags: \&Flags/flags: \&mut Counter/;s/flags.plus/flags.total == 0/;s/, response, \&flags)/, response, \&mut st)/'
reject shared-response 's/flags: \&Flags/flags: \&Response/;s/flags.plus/flags.body.len() == 0/;s/, response, \&flags)/, response, \&response)/'
reject shared-message 's/flags: \&Flags/flags: \&Message/;s/flags.plus/flags.data.count == 0/;s/, response, \&flags)/, response, \&m)/'
reject missing-capability '/^    uses alloc$/d'
reject observe 's/send(\&router/amount(\&m) + send(\&router/'
reject duplicate-release 's/let Message { data } = msg;/let Message { data } = msg; let n0: usize = take(msg);/'
reject hidden-owner 's/body: Vec<u8> }/body: Vec<u8>, extra: Message }/'
echo "Paired transfers passed in both modes, one postcondition trap and $n refusals."

