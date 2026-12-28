#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-return-token.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear token failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod packets;
#[linear]
pub struct Message { pub data: packets::Data }
#[derive(Copy)]
struct Router { permit: Option<u64> }
#[linear]
struct Token { mode: u8 }
#[derive(Copy)]
struct Counter { total: usize }
#[derive(Copy)]
struct Flags { plus: bool }
struct Response { body: Vec<u8> }
impl Router {
    fn start(&self, st: &mut Counter, msg: Message, response: Response, flags: &Flags) -> Token
        uses alloc
        ensures result.mode <= 1
        ensures st.total >= old(st).total
    {
        let Message { data } = msg;
        match self.permit {
            Some(_) => {
                st.total = st.total + data.count + response.body.len();
                let mode: u8 = if flags.plus { 1 } else { 0 };
                Token { mode: mode }
            }
            None => Token { mode: 0 },
        }
    }
    fn finish(&self, st: &mut Counter, ch: Token, flags: &Flags) -> bool
        ensures ch.mode == 0 ==> !result
    {
        let Token { mode } = ch;
        if mode == 0 { return false; }
        st.total > 0 && flags.plus
    }
}
fn count(ch: &Token) -> u8 {
    ch.mode
}
fn run(src: &[u8]) uses io, alloc {
    let current: Option<Message> = wrap(&src);
    match current {
        Some(m) => {
            let seen: usize = amount(&m);
            let router: Router = Router { permit: Some(1u64) };
            let flags: Flags = Flags { plus: seen % 2 == 0 };
            let mut st: Counter = Counter { total: 0 };
            let mut payload: Vec<u8> = vec_new();
            let ok: bool = vec_try_reserve(&mut payload, 1);
            assert ok;
            vec_push(&mut payload, 88);
            let response: Response = Response { body: payload };
            let token: Token = router.start(&mut st, m, response, &flags);
            let mode: u8 = count(&token);
            let ok2: bool = router.finish(&mut st, token, &flags);
            assert st.total == seen + 1;
            print_uint(st.total as u64);
            print_uint(mode as u64);
            print_bool(ok2);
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
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    [ "$("$tmp/client")" = 51true040false ] || fail execution
done
sed 's/result.mode <= 1/result.mode > 1/' "$tmp/main" > "$tmp/trap"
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
reject missing-owner 's/let token: Token = router.start/router.start/'
reject untyped 's/let token: Token =/let token =/'
reject reassignment 's/let token: Token =/let mut token: Token =/'
reject forgotten 's/let ok2: bool = router.finish(.*);/let ok2 = false;/'
reject discard 's/let token: Token = router.start/router.start/; /let mode: u8 = count/d; /let ok2: bool/d; /print_uint(mode/d; /print_bool(ok2)/d'
reject alias 's/let mode: u8 = count/let alias: Token = token; let mode: u8 = count/'
reject twice 's/assert st.total/let bad: bool = router.finish(\&mut st, token, \&flags); assert st.total/'
reject after 's/assert st.total/let bad: u8 = count(\&token); assert st.total/'
reject early 's/let mode: u8 = count/if false { return; } let mode: u8 = count/'
reject sink-borrow 's/finish(\&mut st, token/finish(\&mut st, \&token/'
reject sink-missing 's/let Token { mode } = ch;/let mode: u8 = 1;/'
reject alias-state 's/flags: \&Flags) -> bool/flags: \&mut Counter) -> bool/;s/\&mut st, token, \&flags/\&mut st, token, \&mut st/'
reject nested 's/let token: Token = router.start(.*);/let token: Token = Token { mode: 1 };/'
reject silent-release 's/let Token { mode } = ch;/return false; let Token { mode } = ch;/'
reject after-unwrap 's/let Token { mode } = ch;/let Token { mode } = ch; let a: u8 = ch.mode;/'
reject private-copy 's/struct Token { mode: u8 }/struct Token { pub mode: u8 }/'
reject hidden-owner 's/struct Token { mode: u8 }/struct Token { mode: u8, extra: Message }/'
reject wrong-token 's/Token { mode: mode }/Token { mode: 300 }/'
reject duplicate-argument 's/start(\&mut st, m, response/start(\&mut st, m, m/'
reject duplicate-request 's/assert st.total/let second: usize = take(m); assert st.total/'
reject duplicate-response 's/assert st.total/let n: usize = response.body.len(); assert st.total/'
reject orphan-token 's/fn main()/fn forge() -> Token { let t: Token = Token { mode: 0 }; t } fn main()/'
reject borrowed-copy 's/fn main()/fn forge(t: \&Token) -> Token { t } fn main()/'
reject conditional 's/let ok2: bool = router.finish(.*);/if true { & } let ok2: bool = false;/'
reject wrong-type 's/let token: Token =/let token: u8 =/'
reject raw-erasure 's/fn main()/fn mint() -> Token { Token { mode: 0 } } fn run_bad() { mint(); } fn main()/'
reject ignored-owner 's/fn main()/fn mint() -> Token { Token { mode: 0 } } fn run_bad() { let t: Token = mint(); } fn main()/'
echo "Linear token transfers passed both modes, one failed postcondition and $n refusals."

