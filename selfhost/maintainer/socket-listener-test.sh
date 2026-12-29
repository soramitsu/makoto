#!/bin/sh
# All endpoints are 127.0.0.1. Let the OS choose an unused port.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-listener.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'MKT'
fn main() uses net, io, time {
    let addr = b"127.0.0.1";
    let bad: i64 = os_listen(&addr, 10, 0, 1);
    assert bad < 0;
    let h: i64 = os_listen(&addr, addr.len(), 0, 1);
    assert h > 0;
    let port: i64 = os_local_port(h);
    assert port > 0 && port <= 65535;
    let empty: i64 = os_accept(h, 0);
    assert empty < 0;
    let wrong: i64 = os_send(h, b"X", 0, 1, 0);
    assert wrong < 0;
    let bad_set: i64 = os_tcp_nodelay(h, 1);
    assert bad_set < 0;
    let peer: i64 = os_connect(&addr, 9, port as u16, 3000);
    assert peer > 0 && peer != h;
    let now: i64 = os_steady_ms();
    assert now >= 0;
    let deadline: u64 = (now as u64) + 3000;
    let bad_peer: i64 = os_accept(peer, deadline);
    assert bad_peer < 0;
    let child: i64 = os_accept(h, deadline);
    assert child > 0 && child != h && child != peer;
    let closed: i64 = os_net_close(h);
    assert closed == 0;
    let stale: i64 = os_accept(h, deadline);
    assert stale < 0;
    let local: i64 = os_local_port(child);
    assert local == port;
    let write: i64 = os_send(peer, b"peer", 1, 1, deadline);
    assert write == 1;
    let mut buf = [8u8; 3];
    let read: i64 = os_recv(child, &mut buf, 1, 1, deadline);
    assert read == 1 && buf[0] == 8 && buf[1] == 101 && buf[2] == 8;
    let reply: i64 = os_send(child, b"child", 1, 1, deadline);
    let read_back: i64 = os_recv(peer, &mut buf, 2, 1, deadline);
    assert reply == 1 && read_back == 1 && buf[2] == 104;
    let closed_child: i64 = os_net_close(child);
    let closed_peer: i64 = os_net_close(peer);
    assert closed_child == 0 && closed_peer == 0;
    let second: i64 = os_listen(&addr, 9, 0, 4294967295);
    assert second > 0 && second != h;
    let gone: i64 = os_accept(h, 0);
    assert gone < 0;
    let final_close: i64 = os_net_close(second);
    assert final_close == 0;
    println();
}
MKT
for compiler in "$1" "$2"; do
    "$compiler" < "$tmp/main" > "$tmp/client.c"
    if grep -E 'openssl/|SSL_CTX' "$tmp/client.c"; then exit 1; fi
    if [ "${SANITIZE:-0}" = 1 ]; then
        "${CC:-cc}" -std=c11 -pthread -fsanitize=address,undefined -fno-sanitize-recover=all -Werror=return-type "$tmp/client.c" -o "$tmp/client"
    else
        "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$tmp/client.c" -o "$tmp/client"
    fi
    "$tmp/client" > "$tmp/log"
    while read -r src; do
        code=0
        printf '%s\n' "$src" | "$compiler" > "$tmp/refused.c" 2> "$tmp/err" || code=$?
        [ "$code" -eq 1 ] && [ -s "$tmp/err" ] || exit 1
    done <<'BAD'
fn main() {let h = os_listen(b"127.0.0.1",9,0,1);}
fn main() uses io {let h = os_accept(-1,0);}
fn main() uses net {let h = os_listen(b"a",1,1,2,3);}
fn main() uses net {let h = os_accept(-1);}
fn main() uses net {let h = os_listen(8,1,1,2);}
fn main() uses net {let h = os_listen(b"a",1u64,1,2);}
fn main() uses net {let h = os_listen(b"a",1,1u32,2);}
fn main() uses net {let h = os_listen(b"a",1,1,2u64);}
fn main() uses net {let h = os_accept(0u64,1);}
fn main() uses net {let h = os_accept(-1,1u32);}
fn os_listen()->i64{1} fn main(){}
fn os_accept()->i64{1} fn main(){}
fn bind()->i64 uses net {os_listen(b"127.0.0.1",9,0,1)} fn main() uses fs {let h=bind();}
BAD
done
echo 'Loopback listener, accept, timeouts, stale handles, transfer and 13 refusals passed.'
