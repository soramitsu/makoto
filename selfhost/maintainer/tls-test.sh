#!/bin/sh
# Only the local fixture uses Python, including a real TLS peer
# with certificate verification and an ephemeral test issuer.
set -eu
umask 077
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'MKT'
fn check_peer(h: i64) uses net {
    let mut name: [u8; 4] = [7; 4];
    let small: i64 = os_tls_alpn(h, &mut name[0..1]);
    assert small < 0 && name[0] == 7;
    let n: i64 = os_tls_alpn(h, &mut name);
    assert n == 2 && name[0] == 104 && name[1] == 50 && name[2] == 7;
    let tiny: i64 = os_tls_peer_der(h, &mut name);
    assert tiny < 0 && name[0] == 104 && name[1] == 50 && name[2] == 7;
    let mut leaf: [u8; 4096] = [0; 4096];
    let size: i64 = os_tls_peer_der(h, &mut leaf);
    assert size == CERT_SIZE && leaf[0] == 48;
}
fn main() uses net, io, time, env {
    let mut mode: [u8;1] = [0;1];
    let m: i64 = os_arg(1, &mut mode);
    assert m == 1;
    let mut digits: [u8;5] = [0;5];
    let length: i64 = os_arg(2, &mut digits);
    assert length > 0 && length <= 5;
    let mut i: usize = 0;
    let mut port: u32 = 0;
    while i < length as usize
        decreases 5 - i
    {
        port = port * 10 + ((digits[i] - 48) as u32);
        i = i + 1;
    }
    assert port > 0 && port <= 65535;
    let host = b"127.0.0.1";
    let dns = b"localhost";
    let ca = b"CA_PEM";
    let cert = b"LEAF_PEM";
    let key = b"KEY_PEM";
    let alp = b"\x02h2\x03xyz";
    let empty = b"";
    let mut buf: [u8;4] = [0;4];
    let stale: i64 = os_tls_peer_der(-1, &mut buf);
    assert stale < 0;
    let now: i64 = os_steady_ms();
    assert now >= 0;
    let until: u64 = (now as u64) + 5000;
    if mode[0] >= 80 {
        let listener: i64 = os_listen(&host, 9, port as u16, 1);
        assert listener > 0;
        let invalid: i64 = os_tls_server(listener, &ca, &cert, &key, &alp, until);
        assert invalid < 0;
        let stream: i64 = os_accept(listener, until);
        assert stream > 0;
        let closed: i64 = os_net_close(listener);
        assert closed == 0;
        if mode[0] == 80 {
            let rc: i64 = os_tls_server_no_client_auth(stream, &cert, &key, &alp, until);
            assert rc == 0;
            let no_identity: i64 = os_tls_peer_der(stream, &mut buf);
            assert no_identity < 0;
        } else {
            let rc: i64 = os_tls_server(stream, &ca, &cert, &key, &alp, until);
            if mode[0] != 81 {
                assert rc < 0;
                let after: i64 = os_net_close(stream);
                assert after < 0;
                print_uint(3);
                return;
            }
            assert rc == 0;
            check_peer(stream);
        }
        let got: i64 = os_recv(stream, &mut buf, 1, 1, until);
        assert got == 1 && buf[1] == 107;
        let sent: i64 = os_send(stream, b"ok", 0, 1, until);
        assert sent == 1;
        let shut: i64 = os_shutdown(stream, 1);
        let end: i64 = os_net_close(stream);
        assert shut == 0 && end == 0;
        print_uint(2);
        return;
    }
    let h: i64 = os_connect(&host, 9, port as u16, 3000);
    assert h > 0;
    let before: i64 = os_tls_alpn(h, &mut buf);
    assert before < 0;
    let mut status: i64 = -1;
    if mode[0] == 65 {
        status = os_tls_client(h, &dns, 9, &ca, &cert, &key, &alp, until);
    } else if mode[0] == 66 {
        status = os_tls_client(h, &host, 9, &ca, &cert, &key, &alp, until);
    } else if mode[0] == 67 {
        status = os_tls_client(h, b"untrusted", 9, &ca, &cert, &key, &alp, until);
    } else if mode[0] == 68 {
        status = os_tls_client(h, &host, 9, &empty, &cert, &key, &alp, until);
    } else if mode[0] == 69 {
        status = os_tls_verified(h, &dns, 9, b"h2", 2);
    } else if mode[0] == 70 {
        status = os_tls_client(h, &dns, 9, &ca, &cert, &key, &alp, 0);
    } else if mode[0] == 71 {
        status = os_tls_client(h, &dns, 9, &ca, &cert, &key, b"\x03h2", until);
    } else if mode[0] == 72 {
        status = os_tls_client(h, &dns, 9, &ca, &cert, &empty, &alp, until);
    } else if mode[0] == 73 {
        status = os_tls_client(h, &dns, 9, b"bad", &cert, &key, &alp, until);
    } else if mode[0] == 74 {
        status = os_tls_client(h, &dns, 10, &ca, &cert, &key, &alp, until);
    } else if mode[0] == 75 {
        status = os_tls_client(h, b"local\0host", 10, &ca, &cert, &key, &alp, until);
    } else {
        status = os_tls_client(h, &dns, 9, &ca, &cert, b"bad", &alp, until);
    }
    if mode[0] >= 67 {
        assert status < 0;
        let lost: i64 = os_send(h, b"x", 0, 1, until);
        let close_again: i64 = os_net_close(h);
        assert lost < 0 && close_again < 0;
        print_uint(0);
        return;
    }
    assert status == 0;
    check_peer(h);
    let duplicate: i64 = os_tls_client(h, &dns, 9, &ca, &cert, &key, &alp, until);
    assert duplicate < 0;
    let sent: i64 = os_send(h, b"ok", 1, 1, until);
    let received: i64 = os_recv(h, &mut buf, 2, 1, until);
    assert sent == 1 && received == 1 && buf[2] == 111;
    let close: i64 = os_net_close(h);
    assert close == 0;
    let gone: i64 = os_tls_alpn(h, &mut buf);
    assert gone < 0;
    print_uint(1);
}
MKT
for compiler in "$1" "$2"; do
    while read -r src; do
        rc=0
        printf '%s\n' "$src" | "$compiler" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 1 ] && [ -s "$tmp/error" ] || exit 1
    done <<'BAD'
fn main() { let h = os_tls_verified(-1,b"localhost",9,b"h2",2); }
fn main() uses net { let h = os_tls_connect(-1,b"localhost",9,b"h2",2); }
fn main() uses io { let h = os_tls_server(-1,b"",b"",b"",b"",1); }
fn main() { let h = os_tls_server_no_client_auth(-1,b"",b"",b"",1); }
fn main() { let h = os_tls_client(-1,b"localhost",9,b"",b"",b"",b"",1); }
fn main() uses net { let h = os_tls_client(-1,b"localhost",9,b"",b"",b"",b"",1u32); }
fn main() uses net { let h = os_tls_server(-1,b"",b"",b"",1); }
fn main() uses net { let h = os_tls_server_no_client_auth(-1,b"",b"",b"",b"",1); }
fn main() uses net { let h = os_tls_alpn(-1,b""); }
fn main() uses net { let a=[0u8;8];let h = os_tls_peer_der(-1,&mut a); }
fn main() uses net { let mut a=[0u32;8];let h = os_tls_peer_der(-1,&mut a); }
fn main() uses fs { let mut a=[0u8;8];let h = os_tls_alpn(-1,&mut a); }
fn os_tls_connect()->i64 {0} fn main(){}
fn os_tls_server()->i64 {0} fn main(){}
fn need() -> i64 uses net { os_tls_verified(-1,b"localhost",9,b"h2",2) } fn main() uses io { let x = need(); }
BAD
done
python3 - "$1" "$2" "$tmp/main" <<'PY'
import os
import pathlib
import shlex
import socket
import ssl
import subprocess
import sys
import tempfile
import time

regular,checked,fixture = sys.argv[1:]
prefix = os.environ.get("OPENSSL_PREFIX")
if prefix:
    include = ["-I" + prefix + "/include"]
    link = ["-L" + prefix + "/lib", "-lssl", "-lcrypto"]
    openssl = os.environ.get("OPENSSL", prefix + "/bin/openssl")
else:
    def flags(which):
        raw = subprocess.check_output(["pkg-config", which, "openssl"], text=True)
        return shlex.split(raw)
    include,link = flags("--cflags"),flags("--libs")
    openssl = os.environ.get("OPENSSL", "openssl")
sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if os.getenv("SANITIZE") == "1" else []
compiler = [os.getenv("CC", "cc"), "-std=c11", "-pthread", "-Werror=return-type", *sanitize, *include]
loopback = "127.0.0.1"

# The fixture owns its own short-lived CA and leaf pair. The server
# certificate has distinct DNS and IP SANs. The CN alone cannot pass.
def identity(root):
    def issue(*args):
        subprocess.run([openssl,*args],check=True,cwd=root,stdout=subprocess.DEVNULL)
    def request(stem,name,*args):
        issue("req","-new","-newkey","ec","-pkeyopt","ec_paramgen_curve:P-256",
              "-noenc","-subj","/CN="+name,"-keyout",stem+".key",*args)
    request("issuer","Makoto local issuer","-x509","-days","1","-out","ca.pem",
            "-addext","basicConstraints=critical,CA:TRUE",
            "-addext","keyUsage=critical,keyCertSign,cRLSign")
    request("leaf","untrusted","-out","leaf.csr")
    (root/"ext").write_text("basicConstraints=critical,CA:FALSE\n"
        "subjectAltName=DNS:localhost,IP:127.0.0.1\n"
        "extendedKeyUsage=serverAuth,clientAuth\n"
        "keyUsage=critical,digitalSignature\n")
    issue("x509","-req","-in","leaf.csr","-CA","ca.pem","-CAkey","issuer.key",
          "-set_serial","2","-days","1","-extfile","ext","-out","leaf.pem")
    def pem(name):
        return (root/name).read_text().replace("\n","\\n")
    der = ssl.PEM_cert_to_DER_cert((root/"leaf.pem").read_text())
    data = pathlib.Path(fixture).read_text().replace("CA_PEM",pem("ca.pem"))
    data = data.replace("LEAF_PEM",pem("leaf.pem")).replace("KEY_PEM",pem("leaf.key"))
    return data.replace("CERT_SIZE",str(len(der))).encode()

def context(root,server,auth=True,alpn=True):
    ctx=ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER if server else ssl.PROTOCOL_TLS_CLIENT)
    ctx.maximum_version=ctx.minimum_version=ssl.TLSVersion.TLSv1_3
    ctx.verify_mode=ssl.CERT_REQUIRED
    ctx.load_verify_locations(cafile=str(root/"ca.pem"))
    if server or auth:
        ctx.load_cert_chain(str(root/"leaf.pem"),str(root/"leaf.key"))
    ctx.set_alpn_protocols(["h2"] if alpn else ["test"])
    return ctx

def exchange(root,exe,mode):
    environment = os.environ.copy()
    # The legacy trust call is bound to the provider's compiled-in
    # file. The test-only issuer must stay untrusted in that path.
    environment["SSL_CERT_FILE"] = str(root/"ca.pem")
    environment["SSL_CERT_DIR"] = str(root)
    server = mode >= "P"
    ctx = context(root,not server,mode not in "PR",mode != "S")
    with socket.socket() as listener:
        listener.bind((loopback,0))
        port=listener.getsockname()[1]
        if server:
            listener.close()
        else:
            listener.listen(1)
            listener.settimeout(8)
        proc=subprocess.Popen([exe,mode,str(port)],env=environment,stdout=subprocess.PIPE)
        try:
            if server:
                limit=time.monotonic()+5
                while True:
                    try:
                        peer=socket.create_connection((loopback,port),timeout=5)
                        break
                    except ConnectionRefusedError:
                        if time.monotonic()>=limit or proc.poll() is not None:
                            raise
                        time.sleep(0.01)
            else:
                peer,_=listener.accept()
            with peer:
                peer.settimeout(5)
                if mode in "DFGHIJKL":
                    # Invalid arguments close before a handshake. An
                    # expired deadline may emit the initial ClientHello.
                    data=b""
                    try:
                        while True:
                            piece=peer.recv(4096)
                            if not piece: break
                            data+=piece
                    except ConnectionResetError:
                        pass
                    if mode!="F" and data:
                        raise RuntimeError((mode,"wrote before validating inputs"))
                else:
                    bad = mode in "CERS"
                    try:
                        with ctx.wrap_socket(peer,server_side=not server,server_hostname="localhost" if server else None) as stream:
                            if bad:
                                if stream.recv(1):
                                    raise RuntimeError((mode,"unexpected application data"))
                            else:
                                if stream.version()!="TLSv1.3" or stream.selected_alpn_protocol()!="h2" or not stream.getpeercert():
                                    raise RuntimeError((mode,"peer identity or ALPN"))
                                if server:
                                    stream.sendall(b"k")
                                    if stream.recv(1)!=b"o": raise RuntimeError("client receive")
                                    # Keep this peer open until the server completes shutdown.
                                    # Closing here can reset the stream before shutdown(SHUT_WR).
                                    if stream.recv(1): raise RuntimeError("bytes after reply")
                                    proc.wait(timeout=7)
                                else:
                                    if stream.recv(1)!=b"k": raise RuntimeError("server receive")
                                    stream.sendall(b"o")
                    except (ssl.SSLError,ConnectionResetError):
                        if not bad: raise
            out,_=proc.communicate(timeout=7)
            expected=b"1" if mode in "AB" else b"2" if mode in "PQ" else b"3" if mode in "RS" else b"0"
            if proc.returncode!=0 or out!=expected:
                raise RuntimeError((mode,proc.returncode,out,expected))
        finally:
            if proc.poll() is None: proc.kill()
            proc.wait()

with tempfile.TemporaryDirectory() as dirname:
    root=pathlib.Path(dirname)
    data=identity(root)
    for tool in (regular,checked):
        source=root/"client.c"
        with source.open("wb") as output:
            subprocess.run([tool],input=data,stdout=output,check=True)
        exe=root/"client"
        subprocess.run([*compiler,source,*link,"-o",exe],check=True)
        for mode in "ABCDEFGHIJKLPQRS":
            exchange(root,exe,mode)
    print("Both compilers passed 16 loopback TLS 1.3 cases, including mutual authentication and verification failures.")
PY
