#!/bin/sh
# Exercise Tonic's actual optional-slot helpers and Tokio's consuming
# close with invalid handles. No network connection is needed here.
set -eu
regular=$1
checked=$2
pool=$3/tonic/src/tn_pool.mkt
socket=$3/tokio/src/socket
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slot.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
{
    echo 'mod socket;'
    echo '#[derive(Copy)]'
    echo 'struct Link { broken: bool, draining: bool }'
    sed -n '/^fn shutdown(/,/^}/p; /^fn keep_or_close(/,/^}/p' "$pool"
    cat <<'MKT'
fn install(live: &mut Option<socket::TlsStream>, l: &Link) uses net {
    let s: socket::TlsStream = match socket::invalid() {
        Ok(handle) => handle,
        Err(e) => { return; }
    };
    keep_or_close(&mut live, s, &l);
}
fn main() uses net {
    let mut live: Option<socket::TlsStream> = None;
    let ok = Link { broken: false, draining: false };
    let bad = Link { broken: false, draining: true };
    install(&mut live, &ok);
    install(&mut live, &ok);
    install(&mut live, &bad);
    shutdown(live);
}
#file socket
pub fn invalid() -> Result<TlsStream,i64> { Ok(TlsStream { handle: -1 }) }
MKT
    sed -n '/^fn close_handle(/,/^}/p' "$socket.mkt"
    echo 'impl TlsStream {'
    sed -n '/^impl TlsStream {/,/^}/p' "$socket.mkt" | sed -n '/^    pub fn close(self)/,/^    }/p'
    echo '}'
    echo '#spec socket'
    grep '^pub const EBADF:' "$socket.spec.mkt"
    echo '#[linear]'
    sed -n '/^pub struct TlsStream {/,/^}/p' "$socket.spec.mkt"
    echo 'pub fn invalid() -> Result<TlsStream,i64>;'
    echo 'impl TlsStream {'
    sed -n '/^impl TlsStream {/,/^}/p' "$socket.spec.mkt" | sed -n '/^    pub fn close(self)/,/;$/p'
    echo '}'
} > "$tmp/main"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/main.c"
    set -- -std=c11 -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/main.c" -o "$tmp/main.exe"
    "$tmp/main.exe"
done
echo 'Tonic shutdown, reuse, replacement and draining passed with Tokio close in both modes.'

