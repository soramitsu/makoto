#!/bin/sh
# Only the fixture uses Python to own a temporary IPv4 loopback listener.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-client.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/invalid.mkt" <<'MKT'
fn main() uses net {
    let host = b"127.0.0.1";
    let bad = os_connect(&host, host.len(), 0u16, 30u32);
    assert bad < 0;
    let mut buf = [7u8; 4];
    let receive = os_recv(-1, &mut buf, 1, 2, 0u64);
    assert receive < 0 && buf[1] == 7;
    let sent = os_send(-1, &buf, 1, 2, 0u64);
    assert sent < 0;
    let port = os_local_port(-1);
    assert port < 0;
    let nodelay = os_tcp_nodelay(-1, 1);
    assert nodelay < 0;
    let status = os_shutdown(-1, 2);
    assert status < 0;
    let closed = os_net_close(-1);
    assert closed < 0;
}
MKT
cat > "$tmp/modern.mkt" <<'MKT'
fn connect_once(port: u16) -> i64 uses net {
    let host = b"127.0.0.1!";
    os_connect(&host, 9, port, 3000)
}
fn main() uses net, fs, time {
    let bad = os_connect(b"127.0.0.1", 10, PORT, 100);
    assert bad < 0;
    let zero = os_connect(b"127.0.0.1", 9, PORT, 0);
    assert zero < 0;
    let invalid = os_connect(b"127.0.0.1", 9, PORT, 4294967295u32);
    assert invalid < 0;
    let nul = os_connect(b"127.0.0.1\0", 10, PORT, 100);
    assert nul < 0;
    let stale = connect_once(PORT);
    assert stale > 0;
    let gone = os_net_close(stale);
    assert gone == 0;
    let h = connect_once(PORT);
    assert h > 0 && h != stale;
    let expired = os_net_close(stale);
    assert expired < 0;
    let local = os_local_port(h);
    assert local > 0 && local <= 65535;
    let bad_flag = os_tcp_nodelay(h, 2);
    let enabled = os_tcp_nodelay(h, 1);
    let disabled = os_tcp_nodelay(h, 0);
    assert bad_flag < 0 && enabled == 0 && disabled == 0;
    let mut out: [u8; 4] = [77; 4];
    let file = os_tempfile();
    assert file > 0 && file != h;
    let wrong = os_net_close(file);
    let wrong_sock = os_close(h);
    let bad_send = os_send(file, b"A", 0, 1, 0);
    let bad_read = os_read(h, &mut out, 0, 1);
    let bad_write = os_write(h, b"A", 0, 1);
    let file_ok = os_close(file);
    assert wrong < 0 && wrong_sock < 0 && bad_send < 0 && bad_read < 0 && bad_write < 0 && file_ok == 0;
    let empty = os_recv(h, &mut out, 4, 0, 0);
    let over = os_recv(h, &mut out, 3, 2, 0);
    let max = os_recv(h, &mut out, usize::MAX, 1, 0);
    let silent = os_send(h, b"A", 1, 0, 0);
    let off = os_send(h, b"A", 1, 1, 0);
    assert empty == 0 && over < 0 && max < 0 && silent < 0 && off < 0;
    let now = os_steady_ms();
    assert now >= 0;
    let wait = os_recv(h, &mut out, 0, 2, (now as u64) + 10u64);
    assert wait < 0;
    assert out[0] == 77 && out[1] == 77 && out[2] == 77 && out[3] == 77;
    let sent = os_send(h, b"xAy", 1, 1, u64::MAX);
    assert sent == 1;
    let mode = os_shutdown(h, 3);
    let closed_write = os_shutdown(h, 1);
    assert mode < 0 && closed_write == 0;
    let received = os_recv(h, &mut out, 2, 1, (now as u64) + 3000u64);
    assert received == 1;
    assert out[0] == 77 && out[1] == 77 && out[2] == 82 && out[3] == 77;
    let end = os_recv(h, &mut out, 1, 1, u64::MAX);
    assert end == 0;
    let done = os_net_close(h);
    let again = os_net_close(h);
    let after = os_recv(h, &mut out, 0, 1, 0);
    assert done == 0 && again < 0 && after < 0;
}
MKT
cat > "$tmp/legacy.mkt" <<'MKT'
#io01
fn main() uses io {
    let fd = os_connect(b"127.0.0.1", 9, PORT, 3000);
    assert fd > 0;
    let sent = os_write(fd, b"xAy", 1, 1);
    assert sent == 1;
    let mut dst = [55u8; 3];
    let got = os_read(fd, &mut dst, 1, 1);
    assert got == 1 && dst[0] == 55 && dst[1] == 82 && dst[2] == 55;
    let ok = os_close(fd);
    let repeated = os_close(fd);
    assert ok == 0 && repeated < 0;
}
MKT
cat > "$tmp/local.py" <<'PY'
import os, socket, subprocess, sys
from pathlib import Path
compiler, source = sys.argv[1:3]
path = Path(source)
with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as server:
    server.bind(("127.0.0.1",0))
    server.listen()
    server.settimeout(10)
    port = server.getsockname()[1]
    program = path.read_text().replace("PORT", str(port)).encode()
    cfile = path.with_suffix(".c")
    exe = path.with_suffix(".out")
    with cfile.open("wb") as out:
        subprocess.run([compiler], input=program, stdout=out, check=True)
    args = [os.environ.get("CC", "cc"), "-std=c11", "-Werror=return-type"]
    if os.environ.get("SANITIZE") == "1":
        args += ["-fsanitize=address,undefined"]
    subprocess.run(args+[str(cfile), "-o", str(exe)], check=True)
    child = subprocess.Popen([str(exe)])
    try:
        if path.name == "modern.mkt":
            with server.accept()[0] as stale:
                stale.settimeout(3)
                assert stale.recv(1) == b""
        with server.accept()[0] as client:
            client.settimeout(4)
            assert client.recv(3) == b"A"
            if path.name == "modern.mkt":
                assert client.recv(1) == b""
            client.sendall(b"R")
        assert child.wait(timeout=5) == 0
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()
PY
for compiler in "$regular" "$checked"; do
    printf '%s\n' 'fn main() {}' | "$compiler" > "$tmp/plain.c"
    if grep -q 'f_os_connect' "$tmp/plain.c"; then exit 1; fi
    "$compiler" < "$tmp/invalid.mkt" > "$tmp/invalid.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/invalid.c" -o "$tmp/invalid"
    "$tmp/invalid"
    python3 "$tmp/local.py" "$compiler" "$tmp/modern.mkt"
    python3 "$tmp/local.py" "$compiler" "$tmp/legacy.mkt"
    while IFS= read -r input; do
        rc=0
        printf '%s\n' "$input" | "$compiler" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        if [ "$rc" -ne 1 ] || [ ! -s "$tmp/err" ]; then
            echo "Expected refusal for $input" >&2
            exit 1
        fi
    done <<'REFUSE'
fn main() { let n = os_connect(b"127.0.0.1", 9, 0, 1); }
fn main() uses fs { let n = os_connect(b"127.0.0.1", 9, 0, 1); }
fn main() uses io { let n = os_connect(b"127.0.0.1", 9, 0, 1); }
fn main() uses net, net {}
fn main() uses network {}
fn op() -> i64 uses net { os_connect(b"127.0.0.1", 9, 0, 1) } fn main() uses io { let n = op(); }
fn op() -> i64 uses net { os_net_close(-1) } fn main() uses fs { let n = op(); }
fn main() uses net { let n = os_tempfile(); }
fn main() uses net { let n = os_close(-1); }
fn main() uses net { let n = os_write(-1, b"a", 0, 1); }
fn main() uses fs { let n = os_send(-1, b"a", 0, 1, 0); }
fn main() uses fs { let mut buf = [0u8; 1]; let n = os_recv(-1, &mut buf, 0, 1, 0); }
fn main() uses fs { let n = os_shutdown(-1, 0); }
fn main() uses fs { let n = os_local_port(-1); }
fn main() uses fs { let n = os_tcp_nodelay(-1, 0); }
fn main() uses net { let n = os_connect(b"127.0.0.1", 9, 0); }
fn main() uses net { let n = os_connect(b"127.0.0.1", 9, 65536, 1); }
fn main() uses net { let n = os_connect(b"127.0.0.1", 9, 0u32, 1); }
fn main() uses net { let n = os_connect(b"127.0.0.1", 9, 0, 1u64); }
fn main() uses net { let n = os_connect(0, 9, 0, 1); }
fn main() uses net { let n = os_net_close(0u64); }
fn main() uses net { let n = os_local_port(-1, 0); }
fn main() uses net { let n = os_shutdown(-1, true); }
fn main() uses net { let n = os_tcp_nodelay(-1, 1u16); }
fn main() uses net { let n = os_send(-1, b"a", 0, 1); }
fn main() uses net { let n = os_send(-1, b"a", 0, 1, 1u32); }
fn main() uses net { let buf = [0u8; 1]; let n = os_recv(-1, &mut buf, 0, 1, 1); }
fn main() uses net { let mut buf = [0u8; 1]; let n = os_recv(-1, &buf, 0, 1, 0); }
fn main() uses net { let mut buf = [0u32; 1]; let n = os_recv(-1, &mut buf, 0, 1, 0); }
fn main() uses net { let n = os_tls_verified(-1, b"127.0.0.1", 9, b"test", 4u16); }
fn main() uses net { let n = os_tls_connect(-1, b"127.0.0.1", 9, b"test", 4); }
fn os_send() -> i64 { 1 } fn main() { let n = os_send(); }
REFUSE
    rc=0
    printf '#io01\nfn main() uses io { let n = os_net_close(-1); }\n' |
        "$compiler" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 1 ] && [ -s "$tmp/err" ] || exit 1
done
echo 'Local TCP clients passed 0.1 and 0.2 handles, deadlines, byte windows and 33 refusal controls.'
