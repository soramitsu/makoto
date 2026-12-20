#!/opt/homebrew/bin/python3.12
"""TLS verification matrix for libraries/tokio (socket::tls_client / tls_server over
crates/makoto-cgen/src/host_net.c), driven through the library's own prebuilt
conformance binary `tokio_tls_conformance` and the openssl CLI, loopback only.

  python3.12 tls_review.py PKI_DIR [BINARY]

PKI_DIR comes from make_pki.sh. Each case states what a strict verifier (the
reviewer's expectation, rustls/webpki behaviour where they differ) should do and
what the Makoto side did. Exit 1 when any case marked `must` contradicts it.
"""

import os
import socket
import subprocess
import sys
import time

PKI = sys.argv[1]
BIN = sys.argv[2] if len(sys.argv) > 2 else (
    "/Users/takemiyamakoto/soramitsudev/makoto/libraries/tokio/conformance/tls/target/debug/"
    "tokio_tls_conformance")
OPENSSL = "/opt/homebrew/bin/openssl"


def p(name):
    return os.path.join(PKI, name) if name != "-" else "-"


def free_port(family=socket.AF_INET, host="127.0.0.1"):
    s = socket.socket(family, socket.SOCK_STREAM)
    s.bind((host, 0))
    port = s.getsockname()[1]
    s.close()
    return port


def wait_listen(port, host="127.0.0.1", family=socket.AF_INET, timeout=20.0):
    end = time.time() + timeout
    while time.time() < end:
        try:
            c = socket.socket(family, socket.SOCK_STREAM)
            c.settimeout(0.5)
            c.connect((host, port))
            c.close()
            return True
        except OSError:
            time.sleep(0.05)
    return False


def s_server(cert, key, chain=None, version="-tls1_3", host="127.0.0.1", family=socket.AF_INET):
    port = free_port(family, host)
    acc = f"[{host}]:{port}" if family == socket.AF_INET6 else f"{host}:{port}"
    cmd = [OPENSSL, "s_server", "-accept", acc, "-cert", p(cert), "-key", p(key),
           version, "-naccept", "2", "-rev", "-quiet"]
    if chain:
        cmd += ["-cert_chain", p(chain)]
    proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if not wait_listen(port, host, family):
        proc.kill()
        raise RuntimeError("s_server did not listen: " + " ".join(cmd))
    return proc, port


def makoto_client(connect, verify, port, roots, env=None):
    e = dict(os.environ)
    e.pop("SSL_CERT_FILE", None)
    e.pop("SSL_CERT_DIR", None)
    if env:
        e.update(env)
    r = subprocess.run([BIN, "client", connect, verify, str(port), p(roots), "-", "-", "none", "0"],
                       capture_output=True, timeout=60, env=e)
    return r.returncode, r.stdout.decode("latin-1").strip().replace("\n", " | ")


RESULTS = []


def record(must, name, expect_ok, got_ok, detail):
    agree = expect_ok == got_ok
    tag = "ok" if agree else ("FAIL" if must else "DIFFERS")
    RESULTS.append((tag, name))
    print(f"{tag:8} {name:62} expect={'accept' if expect_ok else 'reject'} "
          f"got={'accept' if got_ok else 'reject'}  [{detail}]")


def client_case(name, cert, key, verify, roots, expect_ok, must=True, chain=None, connect="127.0.0.1",
                version="-tls1_3", env=None, host="127.0.0.1", family=socket.AF_INET):
    proc, port = s_server(cert, key, chain, version, host, family)
    try:
        code, out = makoto_client(connect, verify, port, roots, env)
    finally:
        proc.kill()
        proc.wait()
    got_ok = code == 0 and "handshake ok" in out
    record(must, "client: " + name, expect_ok, got_ok, out[:150])


def makoto_server(client_ca, count=1):
    cmd = [BIN, "server", "0", p("good.pem"), p("good.key"), p(client_ca), "none", str(count)]
    proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    line = proc.stdout.readline().decode()
    if not line.startswith("port "):
        proc.kill()
        raise RuntimeError("server did not start: " + line)
    return proc, int(line.split()[1])


def server_case(name, cert, key, expect_ok, must=True, chain=None, version="-tls1_3", client_ca="ca.pem"):
    proc, port = makoto_server(client_ca)
    cmd = [OPENSSL, "s_client", "-connect", f"127.0.0.1:{port}", version, "-CAfile", p("ca.pem"),
           "-servername", "localhost", "-quiet"]
    if cert:
        cmd += ["-cert", p(cert), "-key", p(key)]
    if chain:
        cmd += ["-cert_chain", p(chain)]
    try:
        c = subprocess.run(cmd, input=b"hello\n", capture_output=True, timeout=30)
    except subprocess.TimeoutExpired:
        c = None
    try:
        out, _ = proc.communicate(timeout=30)
    except subprocess.TimeoutExpired:
        proc.kill()
        out, _ = proc.communicate()
    text = out.decode("latin-1").strip().replace("\n", " | ")
    got_ok = "conn handshake ok" in text
    record(must, "server: " + name, expect_ok, got_ok, text[:150])


def main():
    # Controls.
    client_case("good leaf, verify localhost", "good.pem", "good.key", "localhost", "ca.pem", True)
    client_case("good leaf, verify 127.0.0.1", "good.pem", "good.key", "127.0.0.1", "ca.pem", True)
    client_case("good leaf over ::1, verify ::1", "good.pem", "good.key", "::1", "ca.pem", True,
                connect="::1", host="::1", family=socket.AF_INET6)
    client_case("good chain via CA:TRUE intermediate", "via_ok.pem", "via_ok.key", "localhost", "ca.pem",
                True, chain="inter_ok.pem")
    # Validity and chain.
    client_case("expired leaf", "expired.pem", "expired.key", "localhost", "ca.pem", False)
    client_case("not-yet-valid leaf", "future.pem", "future.key", "localhost", "ca.pem", False)
    client_case("leaf from an unrelated CA", "byother.pem", "byother.key", "localhost", "ca.pem", False)
    client_case("intermediate with CA:FALSE", "via_false.pem", "via_false.key", "localhost", "ca.pem",
                False, chain="inter_false.pem")
    client_case("intermediate without basicConstraints", "via_nobc.pem", "via_nobc.key", "localhost",
                "ca.pem", False, chain="inter_nobc.pem")
    client_case("trust anchor with CA:FALSE", "undernotca.pem", "undernotca.key", "localhost",
                "notca.pem", False)
    client_case("leaf with EKU clientAuth only", "clientonly.pem", "clientonly.key", "localhost",
                "ca.pem", False)
    client_case("TLS 1.2-only server", "good.pem", "good.key", "localhost", "ca.pem", False,
                version="-tls1_2")
    # Names.
    client_case("IP in a DNS SAN, verify 127.0.0.1", "ipdns.pem", "ipdns.key", "127.0.0.1", "ca.pem", False)
    client_case("IP only in CN, verify 127.0.0.1", "cnip.pem", "cnip.key", "127.0.0.1", "ca.pem", False)
    client_case("good leaf, verify 127.0.0.2", "good.pem", "good.key", "127.0.0.2", "ca.pem", False)
    client_case("good leaf, verify wrong.test", "good.pem", "good.key", "wrong.test", "ca.pem", False)
    client_case("good leaf, verify short IPv4 127.1", "good.pem", "good.key", "127.1", "ca.pem", False)
    client_case("good leaf, verify LOCALHOST (case)", "good.pem", "good.key", "LOCALHOST", "ca.pem", True,
                must=False)
    client_case("good leaf, verify localhost. (trailing dot)", "good.pem", "good.key", "localhost.",
                "ca.pem", True, must=False)
    client_case("no SAN, CN=localhost, verify localhost (webpki rejects)", "cnonly.pem", "cnonly.key",
                "localhost", "ca.pem", False, must=False)
    client_case("partial wildcard f*.example.test, verify foo.example.test (webpki rejects)",
                "partial.pem", "partial.key", "foo.example.test", "ca.pem", False, must=False)
    client_case("wildcard *.example.test, verify a.example.test", "wild.pem", "wild.key",
                "a.example.test", "ca.pem", True)
    client_case("wildcard *.example.test, verify a.b.example.test", "wild.pem", "wild.key",
                "a.b.example.test", "ca.pem", False)
    # Trust bundles.
    client_case("empty roots, environment store unset (fallback to default store)", "good.pem",
                "good.key", "localhost", "-", False)
    client_case("empty roots, SSL_CERT_FILE=ca.pem in the environment (must not widen trust)",
                "good.pem", "good.key", "localhost", "-", False, env={"SSL_CERT_FILE": p("ca.pem")})
    client_case("roots file that is empty", "good.pem", "good.key", "localhost", "empty.pem", False)
    client_case("roots: garbage", "good.pem", "good.key", "localhost", "garbage.pem", False)
    client_case("roots: CA then a corrupt PEM block", "good.pem", "good.key", "localhost",
                "ca_then_corrupt.pem", False)
    client_case("roots: CA then plain text", "good.pem", "good.key", "localhost", "ca_then_text.pem",
                True, must=False)
    client_case("roots: a private key only", "good.pem", "good.key", "localhost", "key_only.pem", False)
    # Server side: client certificates required (CLIENT_CA = ca.pem).
    server_case("client cert from the CA (control)", "client.pem", "client.key", True)
    server_case("no client cert", None, None, False)
    server_case("expired client cert", "client_expired.pem", "client_expired.key", False)
    server_case("client cert with EKU serverAuth only", "client_serveronly.pem",
                "client_serveronly.key", False)
    server_case("client cert via CA:FALSE intermediate", "client_via_false.pem", "client_via_false.key",
                False, chain="inter_false.pem")
    server_case("TLS 1.2 client with a valid cert", "client.pem", "client.key", False, version="-tls1_2")
    server_case("client cert from an unrelated CA", "byother.pem", "byother.key", False)
    server_case("CLIENT_CA file is garbage: server must not accept", "client.pem", "client.key", False,
                client_ca="garbage.pem")
    server_case("CLIENT_CA file that is empty, client without a certificate (must not turn mTLS off)",
                None, None, False, client_ca="empty.pem")
    bad =sum(1 for t, _ in RESULTS if t == "FAIL")
    differs = sum(1 for t, _ in RESULTS if t == "DIFFERS")
    print(f"{len(RESULTS)} cases, {bad} must-fail contradictions, {differs} differences from webpki")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
