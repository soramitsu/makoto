"""Build the TLS fixture and run it in both roles on 127.0.0.1.

--release uses the release recipe, which needs a provider the compiler names. Without
it the checked build is used: Homebrew's OpenSSL on macOS, the provider on Linux.
Every certificate and key is made for one run in a temporary directory.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import errno
import os
from pathlib import Path
import shutil
import socket
import ssl
import subprocess
import tempfile

from fixture import BUILD, VARIABLE, compiler, package, released, require

HOST = "127.0.0.1"
PROTO, TIMEOUT, INVALID = -errno.EPROTO, -errno.ETIMEDOUT, -errno.EINVAL


def certificates(tool, directory):
    """Two roots, and a server and a client leaf of the first."""
    def openssl(*args):
        result = subprocess.run([tool, *args], cwd=directory, input=b"", capture_output=True, timeout=30)
        require(result.returncode == 0, (args, result.stderr))

    for name in ("root", "other", "server", "client"):
        request = ["req", "-new", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes",
                   "-subj", f"/CN={name}", "-keyout", f"{name}.key"]
        if name in ("root", "other"):
            openssl(*request, "-x509", "-days", "1", "-addext", "basicConstraints=critical,CA:TRUE", "-out", f"{name}.pem")
        else:
            names = ["-addext", "subjectAltName=DNS:localhost"] if name == "server" else []
            openssl(*request, *names, "-addext", f"extendedKeyUsage={name}Auth", "-out", f"{name}.csr")
            openssl("x509", "-req", "-in", f"{name}.csr", "-CA", "root.pem", "-CAkey", "root.key",
                    "-CAcreateserial", "-days", "1", "-copy_extensions", "copy", "-out", f"{name}.pem")


def environment(directory, variables):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("MAKOTO_TLS_", "SSL_CERT_"))}
    for name, value in variables.items():
        env[name] = (directory / value).read_text("ascii") if name.startswith("MAKOTO_TLS_") and value else value
    return env


def client(binary, directory, mode, expected, variables, mutual=False, minimum=ssl.TLSVersion.TLSv1_3,
           maximum=ssl.TLSVersion.TLSv1_3):
    """The program connects to a Python server."""
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(directory / "server.pem", directory / "server.key")
    context.minimum_version, context.maximum_version = minimum, maximum
    context.set_alpn_protocols(["h2"])
    if mutual:
        context.load_verify_locations(directory / "root.pem")
        context.verify_mode = ssl.CERT_REQUIRED

    def serve(listener):
        raw, _ = listener.accept()
        raw.settimeout(20)
        try:
            with context.wrap_socket(raw, server_side=True) as stream:
                if expected == 0:
                    require(stream.version() == "TLSv1.3" and stream.selected_alpn_protocol() == "h2", "wrong session")
                    require(stream.recv(16) == b"ping", "wrong message")
                    stream.sendall(b"pong")
                    stream.recv(1)
        except (ssl.SSLError, OSError):
            require(expected != 0, "the server failed")

    with socket.socket() as listener, ThreadPoolExecutor(max_workers=1) as pool:
        listener.bind((HOST, 0))
        listener.listen(1)
        listener.settimeout(20)
        peer = pool.submit(serve, listener)
        result = subprocess.run([binary, f"{listener.getsockname()[1]:05d}", mode, "localhost"], cwd=directory,
                                env=environment(directory, variables), input=b"", capture_output=True, timeout=60)
        peer.result()
    output = f"{expected}\n".encode()
    if expected == 0:
        output += ssl.PEM_cert_to_DER_cert((directory / "server.pem").read_text("ascii")) + b"h2!pong!"
    require((result.returncode, result.stdout, result.stderr) == (0, output, b""),
            ("client", mode, variables, result.returncode, result.stdout[:40], result.stderr[:200]))


def server(binary, directory, mode, expected, variables, certificate=False):
    """A Python client connects to the program."""
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    context.load_verify_locations(directory / "root.pem")
    context.set_alpn_protocols(["http/1.1", "h2"])
    if certificate:
        context.load_cert_chain(directory / "client.pem", directory / "client.key")
    keys = {"MAKOTO_TLS_CERT": "server.pem", "MAKOTO_TLS_KEY": "server.key", **variables}
    with subprocess.Popen([binary, "00000", mode, "localhost"], cwd=directory, env=environment(directory, keys),
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
        try:
            port = int(process.stdout.readline())
            try:
                with socket.create_connection((HOST, port), timeout=20) as raw:
                    with context.wrap_socket(raw, server_hostname="localhost") as stream:
                        stream.sendall(b"ping")
                        echo = stream.recv(16)
                        require((echo == b"ping") == (expected == 0), ("server", echo))
            except (ssl.SSLError, OSError):
                require(expected != 0, "the client failed")
            output, errors = process.communicate(timeout=60)
        finally:
            if process.poll() is None:
                process.kill()
    wanted = f"{expected}\n".encode()
    if expected == 0:
        wanted += b"h2"
        if "MAKOTO_TLS_CA" in variables:
            wanted += ssl.PEM_cert_to_DER_cert((directory / "client.pem").read_text("ascii"))
    require((process.returncode, output, errors) == (0, wanted, b""),
            ("server", mode, variables, process.returncode, output[:40], errors[:200]))


def exercise(binary, directory):
    root = {"MAKOTO_TLS_CA": "root.pem"}
    pair = {"MAKOTO_TLS_CERT": "client.pem", "MAKOTO_TLS_KEY": "client.key"}
    client(binary, directory, "M", 0, root)
    client(binary, directory, "M", 0, {**root, **pair}, mutual=True)
    client(binary, directory, "M", PROTO, {"MAKOTO_TLS_CA": "other.pem"})
    client(binary, directory, "M", INVALID, {})
    client(binary, directory, "M", PROTO, root, minimum=ssl.TLSVersion.TLSv1_2, maximum=ssl.TLSVersion.TLSv1_2)
    client(binary, directory, "T", TIMEOUT, root)
    client(binary, directory, "C", 0, {})
    # The fixed store does not hold this root, and the environment cannot name another (D-211).
    client(binary, directory, "V", PROTO, {"SSL_CERT_FILE": str(directory / "root.pem"), "SSL_CERT_DIR": str(directory)})
    server(binary, directory, "S", 0, {})
    server(binary, directory, "S", 0, root, certificate=True)
    server(binary, directory, "S", PROTO, root)
    server(binary, directory, "S", PROTO, {"MAKOTO_TLS_CA": "other.pem"}, certificate=True)
    server(binary, directory, "S", INVALID, {"MAKOTO_TLS_CA": ""})
    print("8 client and 5 server cases passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--openssl", type=Path, default=shutil.which("openssl"), help="an OpenSSL 3 command for the test certificates")
    args = parser.parse_args()
    if not args.openssl:
        parser.error("name an OpenSSL 3 command with --openssl")
    with tempfile.TemporaryDirectory(prefix="makoto-unix-tls-") as tmp:
        directory = Path(tmp).resolve()
        root = package(directory)
        run = compiler(args.kamotsu.resolve(), root, os.environ.get(VARIABLE, ""))
        if args.release:
            _, binary = released(root, run(*BUILD)["release"])
        else:
            run("build")
            binary = root / "target/debug/tls"
        certificates(args.openssl, directory)
        exercise(binary, directory)
