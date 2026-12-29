#!/bin/sh
# Exercise the original std/net bodies and declarations on loopback.
set -eu
regular=$1
checked=$2
src=${STD_ROOT:-std}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linear-net.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/root" <<'MKT'
mod net;
use net::TcpStream;
fn fetch(port: u16, out: &mut [u8]) -> Result<usize, i64> uses net {
    let stream: TcpStream = match net::connect(b"127.0.0.1", port, 3000) {
        Ok(ready) => ready,
        Err(e) => { return Err(e); }
    };
    let response: Result<usize, i64> = stream.recv(&mut out, u64::MAX);
    let closed: i64 = stream.close();
    if closed != 0 { return Err(closed); }
    response
}
fn main() uses net {
    let mut b = [33u8; 2];
    let outcome = fetch(PORT, &mut b);
    match outcome {
        Ok(got) => { assert got == 1 && b[0] == 82 && b[1] == 33; }
        Err(err) => { assert false; }
    }
    let invalid = fetch(0, &mut b);
    match invalid {
        Ok(got) => { assert false; }
        Err(err) => { assert err < 0 && err >= -4095; }
    }
}
MKT
{
    printf '\n#file net\n'
    cat "$src/net.mkt"
    printf '\n#spec net\n'
    cat "$src/net.spec.mkt"
} > "$tmp/module"
{ sed 's/PORT/0/g' "$tmp/root"; cat "$tmp/module"; } > "$tmp/input"
cat > "$tmp/local.py" <<'PY'
import os, socket, subprocess, sys
from pathlib import Path
compiler = sys.argv[1]
tmp = Path(sys.argv[2])
with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as server:
    server.bind(("127.0.0.1", 0))
    server.listen()
    server.settimeout(10)
    port = server.getsockname()[1]
    root = (tmp / "root").read_text().replace("PORT", str(port))
    program = root.encode() + (tmp / "module").read_bytes()
    with (tmp / "client.c").open("wb") as out:
        subprocess.run([compiler], input=program, stdout=out, check=True)
    args = [os.environ.get("CC", "cc"), "-std=c11", "-Werror=return-type"]
    if os.environ.get("SANITIZE") == "1":
        args += ["-fsanitize=address,undefined"]
    subprocess.run(args + [str(tmp / "client.c"), "-o", str(tmp / "client")], check=True)
    child = subprocess.Popen([str(tmp / "client")])
    try:
        with server.accept()[0] as stream:
            stream.settimeout(4)
            stream.sendall(b"R")
            assert stream.recv(1) == b""
        assert child.wait(timeout=5) == 0
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()
PY
mutate() {
    sed "$1" "$tmp/input" > "$tmp/edit"
    if cmp -s "$tmp/input" "$tmp/edit"; then echo "Empty mutation $1" >&2; exit 1; fi
}
proposals() {
    "$checked" < "$1" > "$tmp/out.c"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 6 ]
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/examples"
}
proposals "$tmp/input"
"$tmp/examples"
while IFS= read -r edit; do
    mutate "$edit"
    proposals "$tmp/edit"
    rc=0
    "$tmp/examples" > "$tmp/output" 2>&1 || rc=$?
    if [ "$rc" -ne 101 ]; then echo "Expected checked trap for $edit" >&2;exit 1;fi
done <<'TRAPS'
s/forbids Err(0)/forbids Err(-1)/
s/forbids Ok(2)/forbids Ok(1)/
s/close(TcpStream { handle: 1 }) admits 0/close(TcpStream { handle: 1 }) admits 1/
TRAPS
for compiler in "$regular" "$checked"; do
    python3 "$tmp/local.py" "$compiler" "$tmp"
    while IFS= read -r edit; do
        mutate "$edit"
        rc=0
        "$compiler" < "$tmp/edit" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        if [ "$rc" -ne 1 ] || grep -q '^int main(' "$tmp/bad.c"; then
            echo "Expected refusal for $edit" >&2
            exit 1
        fi
    done <<'REFUSE'
s/let closed: i64 = stream.close();/let closed: i64 = 0;/
s/let closed: i64 = stream.close();/let closed: i64 = stream.close(); let _ = stream.close();/
s/let closed: i64 = stream.close();/let closed: i64 = stream.close(); let second = stream.recv(\&mut out, 0);/
s/let closed: i64 = stream.close();/let other = stream; let closed: i64 = other.close();/
s/let closed: i64 = stream.close();/let closed: i64 = stream.close(0);/
s/let closed: i64 = stream.close();/if false { return Err(-1); } let closed: i64 = stream.close();/
s/let response: Result<usize, i64> = stream.recv/let _ = stream.close(); let response: Result<usize, i64> = stream.recv/
s/fn main() uses net/fn wrong(s: \&TcpStream) -> i64 uses net { s.close() } fn main() uses net/
s/fn main() uses net/fn wrong(s: TcpStream) -> i64 uses net { s.close() } fn main() uses net/
s/fn main() uses net/fn wrong(s: TcpStream) -> i64 uses net { let TcpStream { handle } = s; handle } fn main() uses net/
s/fn main() uses net/fn wrong(s: \&TcpStream) -> i64 { s.handle } fn main() uses net/
s/fn main() uses net/fn main() uses fs/
s/fn main() uses net/struct X { n: i64 } impl X { fn take(self) -> i64 { self.n } } fn main() uses net/
s/close(self)/close(\&self)/
s/close(self)/close(self: TcpStream)/
s/close(self)/close(mut self)/
s/let TcpStream { handle } = self;/let handle: i64 = self.handle;/
s/let TcpStream { handle } = self;/let TcpStream { handle } = self; let copy = self.handle;/
s/let TcpStream { handle } = self;/let TcpStream { handle } = self; let TcpStream { handle } = self;/
s/let TcpStream { handle } = self;/let TcpStream { token } = self;/
s/let TcpStream { handle } = self;/let TcpStream { handle } = self; let _ = self.close();/
REFUSE
done
echo 'Standard TCP stream passed six proposals, three traps, a loopback client and 21 refusal controls.'
