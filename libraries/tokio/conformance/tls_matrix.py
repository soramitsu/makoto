#!/opt/homebrew/bin/python3.12
"""TLS conformance matrix for the tokio library's socket module, on loopback.

usage: tls_matrix.py PATH_TO_TLS_BINARY CERT_DIR

CERT_DIR comes from make_certs.sh (throwaway test CA, server and client
certificates, an unrelated CA and a client certificate it signed). Every
case prints the exact commands, their output and the verdict.
"""
import os
import socket
import subprocess
import sys
import time

B = sys.argv[1]
D = sys.argv[2]
OPENSSL = "openssl"
# The host runtime links this OpenSSL statically (makoto-cgen OPENSSL_ROOT).
OPENSSL3 = "/opt/homebrew/opt/openssl@3/bin/openssl"
CURL = "/usr/bin/curl"


def p(name):
    return os.path.join(D, name)


def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    return port


def wait_port(port, seconds=10):
    end = time.time() + seconds
    while time.time() < end:
        try:
            socket.create_connection(("127.0.0.1", port), timeout=0.2).close()
            return True
        except OSError:
            time.sleep(0.05)
    return False


def show(cmd):
    print("  $ " + " ".join(cmd))


def start_makoto_server(cert, key, client_ca, alpn, count):
    cmd = [B, "server", "0", cert, key, client_ca, alpn, str(count)]
    show(cmd)
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    line = proc.stdout.readline().strip()
    assert line.startswith("port "), line
    return proc, int(line.split()[1])


def finish(proc, timeout=30):
    try:
        out, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        proc.kill()
        out, _ = proc.communicate()
        out += "\n[killed after timeout]"
    return out


def run(cmd, stdin=None, timeout=30, env=None):
    show(cmd if not env else [f"{k}={v}" for k, v in env.items()] + cmd)
    e = dict(os.environ)
    e.pop("SSL_CERT_FILE", None)
    e.pop("SSL_CERT_DIR", None)
    if env:
        e.update(env)
    r = subprocess.run(cmd, input=stdin, capture_output=True, text=True, timeout=timeout, env=e)
    return r.returncode, r.stdout + r.stderr


def makoto_client(connect, verify, port, ca, cert, key, alpn, require, env=None):
    return run([B, "client", connect, verify, str(port), ca, cert, key, alpn, "1" if require else "0"],
               env=env)


def raw_client(connect, verify, port, ca, cert, key, alpn, require, env=None):
    return run([B, "rawclient", connect, verify, str(port), ca, cert, key, alpn, "1" if require else "0"],
               env=env)


def s_server(port, extra, cert="server.pem", key="server.key"):
    cmd = [OPENSSL, "s_server", "-accept", f"127.0.0.1:{port}", "-cert", p(cert),
           "-key", p(key), "-tls1_3", "-rev", "-naccept", "1"] + extra
    show(cmd)
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    # No probe connection: `-naccept 1` would count it. s_server prints
    # ACCEPT once it listens.
    while True:
        line = proc.stdout.readline()
        if not line:
            raise RuntimeError("s_server did not start")
        if line.startswith("ACCEPT"):
            return proc


RESULTS = []


def case(name, ok, detail):
    RESULTS.append((name, ok))
    print(("PASS " if ok else "FAIL ") + name)
    for line in detail.strip().splitlines():
        print("    | " + line)
    print()


def main():
    print("openssl:", subprocess.run([OPENSSL, "version"], capture_output=True, text=True).stdout.strip())
    print("openssl linked by the host:", subprocess.run([OPENSSL3, "version"], capture_output=True, text=True).stdout.strip())
    print("curl:", subprocess.run([CURL, "-V"], capture_output=True, text=True).stdout.splitlines()[0])
    print()

    # 1. Makoto client -> openssl s_server requiring a client certificate,
    #    TLS 1.3, ALPN h2. s_server -rev answers each line reversed.
    for verify in ["localhost", "127.0.0.1"]:
        port = free_port()
        srv = s_server(port, ["-CAfile", p("ca.pem"), "-Verify", "1", "-verify_return_error", "-alpn", "h2"])
        code, out = makoto_client("127.0.0.1", verify, port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
        sout = finish(srv, 10)
        ok = code == 0 and "alpn h2" in out and "reply gnip" in out
        case(f"makoto client (verify {verify}) -> s_server -Verify 1 -tls1_3 -alpn h2", ok,
             out + "\n-- s_server --\n" + sout[-800:])

    # 2. Makoto server -> openssl s_client with a client certificate, ALPN h2.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = run([OPENSSL, "s_client", "-connect", f"127.0.0.1:{port}", "-servername", "localhost",
                     "-CAfile", p("ca.pem"), "-cert", p("client.pem"), "-key", p("client.key"),
                     "-alpn", "h2", "-tls1_3", "-verify_return_error", "-quiet"], stdin="hello\n")
    sout = finish(srv)
    ok = "hello" in out and "conn handshake ok alpn h2" in sout and "server served 1 failed 0" in sout
    case("s_client -tls1_3 -alpn h2 (client cert) -> makoto server requiring client certs", ok,
         out[-800:] + "\n-- makoto server --\n" + sout)

    # 3. Makoto server -> curl (HTTP/1.1, client certificate). macOS's
    #    /usr/bin/curl (LibreSSL 3.3.6) refuses --tlsv1.3 as an option ("not
    #    built-in") but negotiates TLS 1.3, which -v shows; the Makoto server
    #    accepts nothing else.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "both", 1)
    code, out = run([CURL, "-v", "-sS", "--http1.1", "--cacert", p("ca.pem"), "--cert", p("client.pem"),
                     "--key", p("client.key"), "--resolve", f"localhost:{port}:127.0.0.1",
                     f"https://localhost:{port}/"])
    sout = finish(srv)
    body = [l for l in out.splitlines() if not l.startswith(("*", ">", "<", "{", "}"))]
    keep = [l for l in out.splitlines() if "TLSv1.3" in l or "ALPN" in l or "verify" in l or l.startswith("< HTTP")]
    ok = code == 0 and "hello" in body and "SSL connection using TLSv1.3" in out and "alpn http/1.1" in sout
    case("curl --http1.1 (client cert, TLS 1.3 negotiated) -> makoto server", ok,
         "\n".join(keep + body) + "\n-- makoto server --\n" + sout)

    # 4. Makoto client -> Makoto server, mutual TLS, ALPN h2.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = makoto_client("127.0.0.1", "localhost", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv)
    ok = code == 0 and "reply ping" in out and "alpn h2" in out and "peer_certificate_bytes 0" not in sout
    case("makoto client -> makoto server, mutual TLS, ALPN h2", ok, out + "\n-- makoto server --\n" + sout)

    # Negative cases: each must fail closed (no reply line, non-zero exit).
    # 5. Wrong CA on the client.
    port = free_port()
    srv = s_server(port, ["-CAfile", p("ca.pem"), "-Verify", "1", "-verify_return_error", "-alpn", "h2"])
    code, out = makoto_client("127.0.0.1", "localhost", port, p("other-ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    finish(srv, 5)
    case("NEG wrong CA: makoto client trusting another CA -> s_server", code != 0 and "reply" not in out, out)

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = makoto_client("127.0.0.1", "localhost", port, p("other-ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv)
    case("NEG wrong CA: makoto client trusting another CA -> makoto server",
         code != 0 and "reply" not in out and "server served 0" in sout, out + "\n-- makoto server --\n" + sout)

    # 6. Missing client certificate.
    port = free_port()
    srv = s_server(port, ["-CAfile", p("ca.pem"), "-Verify", "1", "-verify_return_error", "-alpn", "h2"])
    code, out = makoto_client("127.0.0.1", "localhost", port, p("ca.pem"), "-", "-", "h2", True)
    sout = finish(srv, 5)
    case("NEG missing client cert: makoto client without cert -> s_server -Verify 1",
         code != 0 and "reply" not in out, out + "\n-- s_server --\n" + sout[-600:])

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = makoto_client("127.0.0.1", "localhost", port, p("ca.pem"), "-", "-", "h2", True)
    sout = finish(srv)
    case("NEG missing client cert: makoto client without cert -> makoto server",
         code != 0 and "reply" not in out and "server served 0" in sout, out + "\n-- makoto server --\n" + sout)

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = run([OPENSSL, "s_client", "-connect", f"127.0.0.1:{port}", "-servername", "localhost",
                     "-CAfile", p("ca.pem"), "-alpn", "h2", "-tls1_3", "-quiet"], stdin="hello\n")
    sout = finish(srv)
    case("NEG missing client cert: s_client without cert -> makoto server",
         "hello" not in out and "server served 0 failed 1" in sout, out[-600:] + "\n-- makoto server --\n" + sout)

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "both", 1)
    code, out = run([CURL, "-sS", "--http1.1", "--cacert", p("ca.pem"),
                     "--resolve", f"localhost:{port}:127.0.0.1", f"https://localhost:{port}/"])
    sout = finish(srv)
    case("NEG missing client cert: curl without cert -> makoto server",
         code != 0 and "hello" not in out and "server served 0" in sout, out + "\n-- makoto server --\n" + sout)

    # 7. Client certificate from an unrelated CA.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = makoto_client("127.0.0.1", "localhost", port, p("ca.pem"), p("rogue.pem"), p("rogue.key"), "h2", True)
    sout = finish(srv)
    case("NEG client cert from another CA -> makoto server",
         code != 0 and "reply" not in out and "server served 0" in sout, out + "\n-- makoto server --\n" + sout)

    # 8. Wrong host name (connect to 127.0.0.1, verify another name).
    port = free_port()
    srv = s_server(port, ["-CAfile", p("ca.pem"), "-Verify", "1", "-alpn", "h2"])
    code, out = makoto_client("127.0.0.1", "wrong.test", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    finish(srv, 5)
    case("NEG wrong host name: verify wrong.test against a localhost/127.0.0.1 certificate",
         code != 0 and "handshake error" in out, out)

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = makoto_client("127.0.0.1", "127.0.0.2", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv)
    case("NEG wrong IP: verify 127.0.0.2 against a 127.0.0.1 certificate (makoto server)",
         code != 0 and "handshake error" in out, out + "\n-- makoto server --\n" + sout)

    # 9. ALPN mismatch.
    port = free_port()
    srv = s_server(port, ["-CAfile", p("ca.pem"), "-Verify", "1", "-alpn", "http/1.1"])
    code, out = makoto_client("127.0.0.1", "localhost", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv, 5)
    case("NEG ALPN mismatch: makoto client requiring h2 -> s_server offering http/1.1",
         code != 0 and "reply" not in out, out + "\n-- s_server --\n" + sout[-600:])

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = run([OPENSSL, "s_client", "-connect", f"127.0.0.1:{port}", "-servername", "localhost",
                     "-CAfile", p("ca.pem"), "-cert", p("client.pem"), "-key", p("client.key"),
                     "-alpn", "http/1.1", "-tls1_3", "-quiet"], stdin="hello\n")
    sout = finish(srv)
    case("NEG ALPN mismatch: s_client offering http/1.1 -> makoto server requiring h2",
         "hello" not in out and "server served 0 failed 1" in sout, out[-600:] + "\n-- makoto server --\n" + sout)

    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "http11", 1)
    code, out = makoto_client("127.0.0.1", "localhost", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv)
    case("NEG ALPN mismatch: makoto client h2 -> makoto server http/1.1",
         code != 0 and "reply" not in out and "server served 0" in sout, out + "\n-- makoto server --\n" + sout)

    # 10. A plain TCP client that never speaks TLS times out at the server.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    s = socket.create_connection(("127.0.0.1", port))
    try:
        s.sendall(b"GET / HTTP/1.1\r\n\r\n")
        data = s.recv(100)
    except ConnectionResetError:
        data = b"<connection reset by the server>"
    s.close()
    sout = finish(srv)
    case("NEG plaintext HTTP to the TLS server is refused", b"hello" not in data and "server served 0" in sout,
         repr(data) + "\n-- makoto server --\n" + sout)

    # 11. Review F1: an empty trust input is refused, never a fallback.
    #     Client: empty roots ("-" or an empty file), even with SSL_CERT_FILE
    #     naming the right CA, is refused before the handshake (kind 4).
    empty = p("empty.pem")
    open(empty, "w").close()
    for label, roots, env in [("no roots, SSL_CERT_FILE=ca.pem", "-", {"SSL_CERT_FILE": p("ca.pem")}),
                              ("an empty roots file", empty, None)]:
        port = free_port()
        srv = s_server(port, ["-alpn", "h2"])
        code, out = makoto_client("127.0.0.1", "localhost", port, roots, "-", "-", "h2", True, env=env)
        finish(srv, 5)
        case(f"NEG F1 makoto client with {label} is refused before the handshake",
             code != 0 and "handshake error kind 4 status -22" in out and "reply" not in out, out)
    #     Server: an empty CLIENT_CA file is refused, it does not turn client
    #     authentication off.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), empty, "h2", 1)
    code, out = run([OPENSSL, "s_client", "-connect", f"127.0.0.1:{port}", "-servername", "localhost",
                     "-CAfile", p("ca.pem"), "-alpn", "h2", "-tls1_3", "-quiet"], stdin="hello\n")
    sout = finish(srv)
    case("NEG F1 makoto server with an empty CLIENT_CA file refuses (s_client without cert)",
         "hello" not in out and "conn handshake error kind 4 status -22" in sout and "server served 0 failed 1" in sout,
         out[-400:] + "\n-- makoto server --\n" + sout)
    #     tls_server_no_client_auth (CLIENT_CA "-") serves a client without a
    #     certificate.
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), "-", "h2", 1)
    code, out = run([OPENSSL, "s_client", "-connect", f"127.0.0.1:{port}", "-servername", "localhost",
                     "-CAfile", p("ca.pem"), "-alpn", "h2", "-tls1_3", "-verify_return_error", "-quiet"],
                    stdin="hello\n")
    sout = finish(srv)
    case("tls_server_no_client_auth: s_client without cert -> makoto server",
         "hello" in out and "conn handshake ok alpn h2 peer_certificate_bytes 0" in sout
         and "server served 1 failed 0" in sout, out[-400:] + "\n-- makoto server --\n" + sout)

    # 12. Review F2: names as rustls/webpki check them (status 0 = refused by
    #     tokio's tls_names after OpenSSL accepted the handshake).
    for label, cert, verify, want in [
            ("CN=localhost and no SAN, verify localhost", "cnonly", "localhost", "refused0"),
            ("partial wildcard f*.example.test, verify foo.example.test", "partial", "foo.example.test", "refused0"),
            ("wildcard *.example.test, verify a.example.test", "wild", "a.example.test", "ok"),
            ("wildcard *.example.test, verify A.Example.TEST", "wild", "A.Example.TEST", "ok"),
            ("wildcard *.example.test, verify a.b.example.test", "wild", "a.b.example.test", "refused"),
            ("wildcard *.example.test, verify example.test", "wild", "example.test", "refused"),
            ("SAN localhost, verify LOCALHOST", "server", "LOCALHOST", "ok"),
            ("invalid host 127.1 (neither an address nor a DNS name)", "server", "127.1", "invalid"),
            ("invalid host local_host- (label ends with -)", "server", "local_host-", "invalid")]:
        port = free_port()
        srv = s_server(port, ["-alpn", "h2"], cert=cert + ".pem", key=cert + ".key")
        code, out = makoto_client("127.0.0.1", verify, port, p("ca.pem"), "-", "-", "h2", True)
        finish(srv, 5)
        if want == "ok":
            ok = code == 0 and "reply" in out
        elif want == "refused0":
            ok = code != 0 and "handshake error kind 3 status 0" in out and "reply" not in out
        elif want == "invalid":
            ok = code != 0 and "handshake error kind 4 status -22" in out and "reply" not in out
        else:
            ok = code != 0 and "handshake error kind 3" in out and "reply" not in out
        case(("" if want == "ok" else "NEG ") + "F2 " + label, ok, out)

    # 13. socket::tls_client_handle, the raw-handle form of tls_client (for
    #     keep-alive pools). "handle after failure: close -9" shows that the
    #     failed upgrade had already closed the handle.
    closed = "handle after failure: close -9"
    port = free_port()
    srv = s_server(port, ["-CAfile", p("ca.pem"), "-Verify", "1", "-verify_return_error", "-alpn", "h2"])
    code, out = raw_client("127.0.0.1", "localhost", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv, 10)
    case("raw handle: good leaf (s_server -Verify 1 -alpn h2), handle returned unchanged",
         code == 0 and "raw handle returned unchanged" in out and "alpn h2" in out and "reply gnip" in out,
         out + "\n-- s_server --\n" + sout[-600:])
    for label, roots, env in [("no roots, SSL_CERT_FILE=ca.pem", "-", {"SSL_CERT_FILE": p("ca.pem")}),
                              ("an empty roots file", empty, None)]:
        port = free_port()
        srv = s_server(port, ["-alpn", "h2"])
        code, out = raw_client("127.0.0.1", "localhost", port, roots, "-", "-", "h2", True, env=env)
        finish(srv, 5)
        case(f"NEG raw handle: {label} is refused before the handshake and the handle closed",
             code != 0 and "handshake error kind 4 status -22" in out and closed in out and "reply" not in out, out)
    for label, cert, verify, want in [
            ("CN=localhost and no SAN, verify localhost", "cnonly", "localhost", "kind 3 status 0"),
            ("partial wildcard f*.example.test, verify foo.example.test", "partial", "foo.example.test",
             "kind 3 status 0"),
            ("wrong host: verify wrong.test against localhost/127.0.0.1", "server", "wrong.test", "kind 3 status -"),
            ("invalid host 127.1", "server", "127.1", "kind 4 status -22")]:
        port = free_port()
        srv = s_server(port, ["-alpn", "h2"], cert=cert + ".pem", key=cert + ".key")
        code, out = raw_client("127.0.0.1", verify, port, p("ca.pem"), "-", "-", "h2", True)
        finish(srv, 5)
        case("NEG raw handle: " + label, code != 0 and "handshake error " + want in out and closed in out
             and "reply" not in out, out)
    port = free_port()
    srv = s_server(port, [])
    code, out = raw_client("127.0.0.1", "localhost", port, p("ca.pem"), "-", "-", "h2", True)
    finish(srv, 5)
    case("NEG raw handle: ALPN h2 required, s_server without ALPN selects none (refused after the handshake)",
         code != 0 and "handshake error kind 5 status 0" in out and closed in out and "reply" not in out, out)
    srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
    code, out = raw_client("127.0.0.1", "localhost", port, p("ca.pem"), p("client.pem"), p("client.key"), "h2", True)
    sout = finish(srv)
    case("raw handle: client certificate accepted by the makoto server requiring client certs",
         code == 0 and "reply ping" in out and "server served 1 failed 0" in sout,
         out + "\n-- makoto server --\n" + sout)
    for label, cert, key in [("a client certificate from another CA", "rogue.pem", "rogue.key"),
                             ("no client certificate", "-", "-")]:
        srv, port = start_makoto_server(p("server.pem"), p("server.key"), p("ca.pem"), "h2", 1)
        code, out = raw_client("127.0.0.1", "localhost", port, p("ca.pem"),
                               p(cert) if cert != "-" else "-", p(key) if key != "-" else "-", "h2", True)
        sout = finish(srv)
        case(f"NEG raw handle: {label} -> makoto server requiring client certs",
             code != 0 and "reply ping" not in out and "server served 0 failed 1" in sout,
             out + "\n-- makoto server --\n" + sout)

    # 14. A reference name with a trailing dot ("localhost.") against a leaf
    #     whose SAN is DNS:localhost. webpki accepts it and so does tokio's
    #     tls_names (names_corpus.py prints both); the frozen compiler's host
    #     passes the name to SSL_set1_host, and OpenSSL's X509_check_host does
    #     not strip the dot, so the handshake fails (status < 0) before
    #     tls_names runs (whose refusals have status 0). Callers see a refusal.
    for label, fn in [("tls_client", makoto_client), ("tls_client_handle", raw_client)]:
        port = free_port()
        srv = s_server(port, ["-alpn", "h2"])
        code, out = fn("127.0.0.1", "localhost.", port, p("ca.pem"), "-", "-", "h2", True)
        finish(srv, 5)
        case(f"NEG trailing dot: {label} verify localhost. is refused in the handshake (OpenSSL), not by tls_names",
             code != 0 and "handshake error kind 3 status -" in out and "reply" not in out, out)
    #     The same OpenSSL (3.5, the one the host links), on its own:
    for verify, want_ok in [("localhost.", False), ("localhost", True)]:
        port = free_port()
        srv = s_server(port, [])
        code, out = run([OPENSSL3, "s_client", "-connect", f"127.0.0.1:{port}", "-servername", "localhost",
                         "-CAfile", p("ca.pem"), "-verify_hostname", verify, "-verify_return_error", "-tls1_3"],
                        stdin="hello\n", timeout=15)
        finish(srv, 5)
        if want_ok:
            ok = code == 0 and "Verify return code: 0 (ok)" in out
        else:
            ok = code != 0 and "Verify return code: 62 (hostname mismatch)" in out
        lines = [x for x in out.splitlines() if "erif" in x or "error" in x or x.startswith("  $")]
        case(("" if want_ok else "NEG ") + f"trailing dot: openssl 3.5 s_client -verify_hostname {verify} "
             "(OpenSSL's own check)", ok, "\n".join(lines))

    passed = sum(1 for _, ok in RESULTS if ok)
    print(f"{passed} of {len(RESULTS)} TLS cases passed")
    sys.exit(0 if passed == len(RESULTS) else 1)


if __name__ == "__main__":
    main()
