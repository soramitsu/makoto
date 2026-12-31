#!/bin/sh
# The client and the complete pinned closure run as emitted. Only the
# local server, port selection and process supervision use Python.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reqwest-loop.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$tmp/loopback/src"
for item in reqwest tokio url http1; do cp -R "$catalog/$item" "$tmp/"; done
cat > "$tmp/loopback/Kamotsu.toml" <<'MANIFEST'
[package]
name = "loopback"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
net = true
thread = true
time = true
[dependencies]
reqwest = { path = "../reqwest" }
MANIFEST
cat > "$tmp/template" <<'MKT'
fn main() uses alloc, io, net, thread, time {
    let mut cfg = rq_client::default_config();
    cfg.redirect_limit = 2;
    cfg.timeout_ms = 30000;
    let connected = rq_client::plain_client(cfg);
    match connected {
        Ok(client) => {
            let request = rq_request::request(b"POST", b"http://127.0.0.1:PORT/begin");
            match request {
                Ok(req) => {
                    let mut out: [u8; 64] = [0; 64];
                    let response = rq_client::send(&client, &req, &mut out, u64::MAX);
                    match response {
                        Ok(res) => {
                            assert res.status == 200;
                            assert res.redirects == 1;
                            assert res.body_len == 2 && out[0] == 79 && out[1] == 75;
                            print_uint(res.status as u64);
                            print_uint(res.redirects as u64);
                            print_bytes(&out[0..res.body_len]);
                        }
                        Err(e) => { print_uint(3); }
                    }
                }
                Err(e) => { print_uint(2); }
            }
        }
        Err(e) => { print_uint(1); }
    }
}
MKT
cat > "$tmp/local.py" <<'PY'
from pathlib import Path
import os, socket, subprocess, sys, shlex
tmp = Path(sys.argv[1])
app = tmp / "loopback"
package = sys.argv[2]
source = tmp / "locked"
cfile = tmp / "client.c"
exe = tmp / "client"
args = [os.environ.get("CC", "cc"), "-std=c11", "-pthread", "-Werror=return-type"]
if os.environ.get("SANITIZE") == "1":
    args.extend(["-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
args += [str(cfile), "-o", str(exe)]
prefix = os.environ.get("OPENSSL_PREFIX")
if prefix:
    args.extend(["-I"+prefix+"/include", "-L"+prefix+"/lib", "-lssl", "-lcrypto"])
else:
    args.extend(shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","openssl"], text=True)))
with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as server:
    server.bind(("127.0.0.1",0))
    port = server.getsockname()[1]
    (app / "src" / "main.mkt").write_text((tmp / "template").read_text().replace("PORT", str(port)))
    subprocess.run([package,"freeze",app,tmp / "pin"], check=True)
    with source.open("wb") as out:
        subprocess.run([package,"locked",app,tmp / "pin"], stdout=out, check=True)
    if source.read_bytes().count(b"\n#file ") != 28:
        raise SystemExit("incomplete Reqwest source archive")
    server.listen()
    server.settimeout(30)
    for compiler in sys.argv[3:]:
        with cfile.open("wb") as out, source.open("rb") as src:
            subprocess.run([compiler], stdin=src, stdout=out, check=True)
        subprocess.run(args, check=True)
        proc = subprocess.Popen([exe],stdout=subprocess.PIPE)
        try:
            for request, response in [
                (b"POST /begin HTTP/1.1",b"303 See Other\r\nLocation: /final\r\nContent-Length: 0\r\n\r\n"),
                (b"GET /final HTTP/1.1",b"200 OK\r\nContent-Length: 2\r\n\r\nOK"),
            ]:
                conn, peer = server.accept()
                if peer[0] != "127.0.0.1": raise RuntimeError("non-loopback peer")
                with conn:
                    conn.settimeout(30)
                    data = b""
                    while b"\r\n\r\n" not in data:
                        chunk = conn.recv(4096)
                        if not chunk or len(data) > 8192: raise ValueError(data)
                        data += chunk
                    if data.split(b"\r\n")[0] != request: raise ValueError(data)
                    status, body = response.split(b"\r\n",1)
                    conn.sendall(b"HTTP/1.1 "+status+b"\r\nConnection: close\r\n"+body)
            out, _ = proc.communicate(timeout=30)
            if proc.returncode != 0 or out != b"2001OK": raise RuntimeError((proc.returncode,out))
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
PY
python3 "$tmp/local.py" "$tmp" "$package" "$regular" "$checked"
echo 'Reqwest completed a local POST, 303 redirect and GET response in both builds.'

