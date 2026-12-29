#!/bin/sh
# Compile against all pinned Tokio declarations. Empty inputs are refused
# by the original socket module before either path opens a connection.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
package=${3:?supply the package tool}
libraries=${4:?supply the ports libraries directory}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tokio-choice.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/tokio" "$tmp/client" "$tmp/client/src"
cp -R "$libraries/tokio/Kamotsu.toml" "$libraries/tokio/src" "$tmp/tokio/"
cat > "$tmp/client/Kamotsu.toml" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
io = true
alloc = true
net = true
time = true
thread = true
[dependencies]
tokio = { path = "../tokio" }
TOML
cat > "$tmp/client/src/main.mkt" <<'MKT'
fn rejected(e: socket::NetError) -> i64 {
    if e.kind != socket::INVALID { return 1; }
    e.status
}
fn read_chunk(io: &Result<socket::TcpStream, socket::TlsStream>, out: &mut [u8], deadline_ms: u64) -> i64
    uses net, time
    ensures out.len() == old(out).len()
{
    let count: i64 = match io {
        Ok(stream) => {
            let read: Result<usize, socket::NetError> = stream.read(&mut out, deadline_ms);
            match read {
                Ok(n) => if n > out.len() || n > 1073741824 { -1 } else { n as i64 },
                Err(e) => e.status,
            }
        }
        Err(tls) => {
            let read: Result<usize, socket::NetError> = tls.read(&mut out, deadline_ms);
            match read {
                Ok(n) => if n > out.len() || n > 1073741824 { -2 } else { n as i64 },
                Err(e) => e.status,
            }
        }
    };
    count
}
fn finish(io: Result<socket::TcpStream, socket::TlsStream>) -> i64 uses net {
    match io {
        Ok(stream) => stream.close(),
        Err(tls) => tls.close(),
    }
}
fn probe(secure: bool, host: &[u8], roots: &[u8]) -> i64 uses net, time {
    let mut out: [u8; 4] = [0u8; 4];
    if secure {
        let empty: [u8; 1] = [0u8; 1];
        let opened = socket::connect_tls(&host, 0, &roots, &empty[0..0], &empty[0..0], &empty[0..0], false, 0);
        let tls = match opened {
            Ok(stream) => stream,
            Err(e) => {
                let code = rejected(e);
                return code;
            }
        };
        let io: Result<socket::TcpStream, socket::TlsStream> = Err(tls);
        let count = read_chunk(&io, &mut out, 0);
        let closed: i64 = finish(io);
        return count;
    }
    let opened = socket::connect(&host, 0, 0);
    let tcp = match opened {
        Ok(stream) => stream,
        Err(e) => {
            let code = rejected(e);
            return code;
        }
    };
    let io: Result<socket::TcpStream, socket::TlsStream> = Ok(tcp);
    let count = read_chunk(&io, &mut out, 0);
    let closed: i64 = finish(io);
    count
}
fn main() -> u8 uses net, time {
    let host = b"";
    let roots = b"";
    let tls = probe(true, &host, &roots);
    let tcp = probe(false, &host, &roots);
    if tls != socket::EINVAL { return 1; }
    if tcp != socket::EINVAL { return 2; }
    0
}
MKT
"$package" lock "$tmp/client" > "$tmp/lock"
"$package" source "$tmp/client" > "$tmp/source"
"$package" locked "$tmp/client" "$tmp/lock" > "$tmp/locked"
cmp "$tmp/source" "$tmp/locked"
[ "$(grep -c '^#file ' "$tmp/locked")" -eq 9 ]
[ "$(grep -c '^#spec ' "$tmp/locked")" -eq 9 ]
build() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" "$tmp/client.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/run"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" "$tmp/client.c" $(pkg-config --cflags --libs openssl) -o "$tmp/run"
    fi
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/client.c"
    build
    "$tmp/run"
done
echo 'The locked Tokio client passed TCP and TLS input refusals without connecting.'
