#!/bin/sh
# Unmodified Actix, HTTP/1 and Tokio libraries, including their companions.
# Test functions run offline. No network listener or external service is used.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-actix-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Actix package failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" "$tmp/server.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/program"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" "$tmp/server.c" $(pkg-config --cflags --libs openssl) -o "$tmp/program"
    fi
}
locked() {
    "$package" lock "$1" > "$tmp/lock"
    "$package" source "$1" > "$tmp/source"
    "$package" locked "$1" "$tmp/lock" > "$tmp/locked"
    cmp "$tmp/source" "$tmp/locked" || fail drift
    [ "$(grep -c '^#file ' "$tmp/locked")" -eq 26 ] || fail modules
    [ "$(grep -c '^#spec ' "$tmp/locked")" -eq 26 ] || fail specifications
    [ "$(grep -c '^example ' "$tmp/locked")" -eq 490 ] || fail examples
    [ "$(grep -c '^#\[test\]' "$tmp/locked")" -eq 17 ] || fail tests
}
# Compare bytes, including all eighteen unused bytes in the route list
# output and the CRLF delimiters in the header fixture.
{
    cat <<'TEXT'
Thu, 01 Jan 1970 00:00:00 GMT
Sun, 06 Nov 1994 08:49:37 GMT
Fri, 31 Dec 9999 23:59:59 GMT
Tue, 29 Feb 2000 00:00:00 GMT
10-1835
TEXT
    printf '%s' '14GET, POST, PUT'
    n=0
    while [ "$n" -lt 18 ]; do
        printf '\000'
        n=$((n+1))
    done
    printf '\n'
    cat <<'TEXT'
-1/healthz%2F%25%2
truefalsefalsefalse
JSON payload (8193 bytes) is larger than allowed (limit: 8192 bytes).
JSON payload has exceeded limit (16384 bytes).
TEXT
    printf '%s\r\n' 'content-type: application/json' 'cache-control: no-store' 'cache-control: private'
    cat <<'TEXT'
content-type, cache-control
truetruefalsetruefalsefalse
truetruetruetruefalsefalsefalse
210020011220
1
2
6
3
1
6 5
2
3
3
1
5
7
0
4
1
111
10
2
10
2
TEXT
} > "$tmp/expected"
locked "$catalog/actix_web"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/server.c" || fail "library build"
    link -DMAKOTO_TEST
    "$tmp/program" > "$tmp/actual" || fail "library test"
    cmp "$tmp/expected" "$tmp/actual" || fail "library output"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/server.c")" -eq 490 ] || fail coverage
# A separate application uses only public APIs. Its explicit second
# dependency causes the resolver to place HTTP/1 after Tokio.
for sub in actix_web http1 tokio; do
    mkdir "$tmp/$sub"
    cp -R "$catalog/$sub/Kamotsu.toml" "$catalog/$sub/src" "$tmp/$sub/"
done
mkdir -p "$tmp/connection/src"
cat > "$tmp/connection/Kamotsu.toml" <<'TOML'
[package]
name = "connection"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
alloc = true
thread = true
net = true
time = true

[dependencies]
actix_web = { path = "../actix_web" }
http1 = { path = "../http1" }
TOML
cat > "$tmp/connection/src/main.mkt" <<'MKT'
fn main() uses io, alloc, thread {
    let fresh: Option<aw_server::Server> = aw_server::new(2);
    match fresh {
        Some(s) => {
            let mut st: aw_conn::State = aw_conn::state(&s);
            let live: u64 = s.accepted();
            let served: u64 = st.served();
            let closing: bool = st.closing();
            let buffered: usize = st.buffered();
            let mut receive: [u8; 4] = [9; 4];
            let moved: usize = st.take_buffered_into(&mut receive);
            let rest: Vec<u8> = st.take_buffered();
            print_uint(live);
            print_uint(served);
            print_bool(closing);
            print_uint(buffered as u64);
            print_uint(moved as u64);
            print_uint(receive[0] as u64);
            print_uint(rest.len() as u64);
        }
        None => print_uint(9),
    }
    let mut head: [usize; 6] = [0; 6];
    let mut fields: [usize; 4] = [0; 4];
    let count: i64 = h1_request::parse_request_head(b"GET /abc HTTP/1.1\r\nHost: a\r\n\r\n", 64, 64, 1, &mut head, &mut fields);
    assert count == 30;
    assert head[0] == 0 && head[1] == 3 && head[2] == 4 && head[3] == 8;
    assert head[4] == 1 && head[5] == 1;
    assert fields[0] == 19 && fields[1] == 23 && fields[2] == 25 && fields[3] == 26;
    print_uint(count as u64);
    let short: i64 = h1_request::parse_request_head(b"GET /abc HTTP/1.1\r\nHost: a\r\n\r", 64, 64, 1, &mut head, &mut fields);
    let bad: i64 = h1_request::parse_request_head(b"GET /abc HTTP/1.1\nHost: a\r\n\r\n", 64, 64, 1, &mut head, &mut fields);
    print_bool(short == 0 && bad < 0);
}
MKT
locked "$tmp/connection"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/server.c" || fail "client build"
    link
    out=$("$tmp/program") || fail "client run"
    [ "$out" = '10false009030true' ] || fail "client output $out"
done
echo 'Actix passed 26 locked modules, 17 offline tests, 490 checked examples and the connection client.'
