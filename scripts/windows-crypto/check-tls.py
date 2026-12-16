"""Build and verify the Windows TLS client, then exercise it on loopback."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import socket
import ssl
import subprocess
import tempfile

from fixture import build, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def certificates(tool, directory):
    """Issue two throwaway trust roots and distinct server/client leaves."""
    def openssl(*args):
        result = subprocess.run([tool, *args], cwd=directory, input=b"", capture_output=True, timeout=30)
        require(result.returncode == 0, (args, result.stderr))

    for name in ("root", "other", "server", "client"):
        request = ["req", "-new", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                   "-nodes", "-subj", f"/CN={name}", "-keyout", f"{name}.key"]
        if name in ("root", "other"):
            openssl(*request, "-x509", "-days", "1", "-addext", "basicConstraints=critical,CA:TRUE",
                    "-out", f"{name}.pem")
        else:
            extension = ["-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1"] if name == "server" else []
            openssl(*request, *extension, "-addext", f"extendedKeyUsage={name}Auth", "-out", f"{name}.csr")
            openssl("x509", "-req", "-in", f"{name}.csr", "-CA", "root.pem", "-CAkey", "root.key",
                    "-CAcreateserial", "-days", "1", "-copy_extensions", "copy", "-out", f"{name}.pem")


def exercise(binary, directory):
    def pem(name):
        return (directory / name).read_text(encoding="ascii")

    server_der = ssl.PEM_cert_to_DER_cert(pem("server.pem"))
    client_der = ssl.PEM_cert_to_DER_cert(pem("client.pem"))
    empty = directory / "empty"
    empty.mkdir()
    runs = 0

    def case(mode, *, name="localhost", protocol="h2", expected=0, store="root", ca=None,
             mutual=False, key="client", tls12=False):
        nonlocal runs
        runs += 1
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(directory / "server.pem", directory / "server.key")
        if tls12:
            context.maximum_version = ssl.TLSVersion.TLSv1_2
        else:
            context.minimum_version = ssl.TLSVersion.TLSv1_3
        if protocol:
            context.set_alpn_protocols([protocol])
        if mutual:
            context.load_verify_locations(directory / "root.pem")
            context.verify_mode = ssl.CERT_REQUIRED
        names = []
        context.sni_callback = lambda stream, host, ctx: names.append(host)

        def serve(listener):
            raw, _ = listener.accept()
            with raw:
                raw.settimeout(10)
                if expected in (-22, -110):
                    # No TLS server reply. An invalid argument or an expired
                    # handshake must close the socket instead of waiting.
                    while raw.recv(4096):
                        pass
                    return
                try:
                    secure = context.wrap_socket(raw, server_side=True, suppress_ragged_eofs=False)
                except (ssl.SSLError, ConnectionError):
                    if expected == -71:
                        return
                    raise
                with secure:
                    if expected:
                        require(expected == -71 and mode == "C" and not protocol, "unexpected handshake")
                        return
                    require(secure.version() == "TLSv1.3", secure.version())
                    require(secure.selected_alpn_protocol() == protocol, "ALPN mismatch")
                    if mutual:
                        require(secure.getpeercert(binary_form=True) == client_der, "wrong client leaf")
                    require(secure.recv(16) == b"ping", "wrong send window")
                    secure.sendall(b"pong")
                    require(secure.recv(1) == b"", "missing TLS close_notify")

        env = {k: v for k, v in os.environ.items() if not k.startswith("MAKOTO_TLS_")}
        env.update(SSL_CERT_FILE=str(directory / f"{store}.pem"), SSL_CERT_DIR=str(empty))
        if ca:
            env["MAKOTO_TLS_CA"] = pem(f"{ca}.pem")
        if mutual:
            env.update(MAKOTO_TLS_CERT=pem("client.pem"), MAKOTO_TLS_KEY=pem(f"{key}.key"))
        with socket.socket() as listener, ThreadPoolExecutor(max_workers=1) as pool:
            listener.bind(("127.0.0.1", 0))
            listener.listen(1)
            listener.settimeout(10)
            peer = pool.submit(serve, listener)
            port = listener.getsockname()[1]
            result = subprocess.run([binary, f"{port:05d}", mode, name], env=env, cwd=directory,
                                    input=b"", capture_output=True, timeout=20)
            detail = (runs, mode, name, result.returncode, result.stdout[:50], result.stderr[:200])
            require(result.returncode == 0 and not result.stderr, detail)
            peer.result()
        output = f"{expected}\n".encode()
        if not expected:
            require(names == [None if name == "127.0.0.1" else name], ("wrong SNI", names))
            output += server_der + (protocol or "").encode("ascii") + b"!pong!"
        require(result.stdout == output, detail)

    case("C", name="application-auth", store="other")
    case("C", protocol=None, expected=-71)
    case("V")
    case("V", protocol=None)
    case("V", name="mismatch", expected=-71)
    case("V", store="other", expected=-71)
    case("V", tls12=True, expected=-71)
    case("M", ca="root", store="other", mutual=True, protocol="http/1.1")
    case("M", ca="root", name="127.0.0.1")
    case("M", protocol=None)
    case("M", ca="other", expected=-71)
    case("M", ca="root", mutual=True, key="server", expected=-22)
    case("A", expected=-22)
    case("T", expected=-110)
    print(f"{runs} Windows TLS loopback cases passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu.exe")
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"))
    parser.add_argument("--openssl", type=Path, help="OpenSSL 3 CLI for temporary test credentials")
    args = parser.parse_args()
    openssl = args.openssl or next((p for p in (
        Path("C:/Program Files/Git/mingw64/bin/openssl.exe"),
        Path("C:/Program Files/Git/usr/bin/openssl.exe")) if p.is_file()), None) or shutil.which("openssl")
    if not openssl:
        parser.error("supply an OpenSSL 3 executable with --openssl")
    with tempfile.TemporaryDirectory(prefix="makoto-tls-") as tmp:
        directory = Path(tmp)
        binary = build(args.kamotsu.resolve(), directory, args.architecture, "tls")
        certificates(Path(openssl).resolve(), directory)
        exercise(binary, directory)
