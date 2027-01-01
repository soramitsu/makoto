"""Build and verify Windows TLS in both roles on loopback."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import socket
import ssl
import subprocess
import tempfile

from build import msvc_environment
from fixture import build, require
from formal.native.core_binding import run_checker
from stage import WINDOWS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def trace(arch, provider, output, linker):
    """Supply MSVC and process observations to the Makoto history checker."""
    env = msvc_environment(arch)
    compiler = shutil.which("cl.exe", path=env["PATH"])
    require(compiler, "missing MSVC compiler for TLS probe")
    inputs = [(provider / "provider.lock").read_bytes(),
              (WINDOWS / "tls.c").read_bytes(), (WINDOWS / "tls.h").read_bytes()]
    with tempfile.TemporaryDirectory(prefix="tls-probe-") as tmp:
        work = Path(tmp)
        plan = json.loads(run_checker(
            "windows/tls_cases", ["probe", arch], [*inputs, (provider / "lib/tls.obj").read_bytes()],
            trailing=[work, WINDOWS, provider / "include", ROOT / "formal/native/windows/tls_probe.c"]))
        options = dict(env=env, cwd=work, timeout=60, stdin=subprocess.DEVNULL)
        subprocess.run([compiler, *plan["compile"]], check=True, **options)
        subprocess.run([linker, *plan["tls"]], check=True, **options)
        histories = subprocess.check_output([work / "tls.exe"], **options)
        subprocess.run([linker, *plan["changed"]], check=True, **options)
        control = subprocess.run([work / "changed.exe"], capture_output=True, **options)
    output.parent.mkdir(parents=True, exist_ok=True)
    report = json.loads(run_checker(
        "windows/tls_cases", ["publish", arch], [*inputs, histories, control.stdout, control.stderr],
        trailing=[str(control.returncode), output]))
    print(f"{arch} matched the ROOT setup checks and {len(histories)} compiled handshake histories "
          f"for {report['object']}")


def certificates(tool, directory):
    """Issue two throwaway trust roots and distinct server/client leaves."""
    def openssl(*args):
        result = subprocess.run([tool, *args], cwd=directory, input=b"", capture_output=True, timeout=30)
        require(result.returncode == 0, (args, result.stderr))
        return result.stdout

    server_names = {"server": "DNS:localhost,IP:127.0.0.1",
                    "partial": "DNS:f*.example.test", "wildcard": "DNS:*.example.test"}
    for name in ("root", "other", "client", "cn", *server_names):
        subject = "cn.example.test" if name == "cn" else name
        request = ["req", "-new", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                   "-nodes", "-subj", f"/CN={subject}", "-keyout", f"{name}.key"]
        if name in ("root", "other"):
            openssl(*request, "-x509", "-days", "1", "-addext", "basicConstraints=critical,CA:TRUE",
                    "-out", f"{name}.pem")
        else:
            extension = ["-addext", "subjectAltName=" + server_names[name]] if name in server_names else []
            role = "client" if name == "client" else "server"
            openssl(*request, *extension, "-addext", f"extendedKeyUsage={role}Auth", "-out", f"{name}.csr")
            openssl("x509", "-req", "-in", f"{name}.csr", "-CA", "root.pem", "-CAkey", "root.key",
                    "-CAcreateserial", "-days", "1", "-copy_extensions", "copy", "-out", f"{name}.pem")

    # OpenSSL looks up an issuer by hash in a CA directory. Verify the
    # directory independently so a misnamed file cannot make D-211 pass.
    subject = openssl("x509", "-in", "root.pem", "-subject_hash", "-noout").strip().decode("ascii")
    require(len(subject) == 8 and all(c in "0123456789abcdef" for c in subject), subject)
    (directory / "roots").mkdir()
    shutil.copyfile(directory / "root.pem", directory / "roots" / (subject + ".0"))
    openssl("verify", "-no-CAfile", "-no-CAstore", "-CApath", "roots", "-verify_hostname", "localhost",
            "server.pem")


def exercise(binary, directory):
    def pem(name):
        return (directory / name).read_text(encoding="ascii")

    client_der = ssl.PEM_cert_to_DER_cert(pem("client.pem"))
    runs = 0

    def case(mode, *, name="localhost", protocol="h2", expected=0, store="root", ca_dir=False, ca=None,
             mutual=False, key="client", tls12=False, credentials=None, leaf="server"):
        nonlocal runs
        runs += 1
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(directory / f"{leaf}.pem", directory / f"{leaf}.key")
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

        env = {k: v for k, v in os.environ.items()
               if not k.startswith("MAKOTO_TLS_") and k not in ("SSL_CERT_FILE", "SSL_CERT_DIR")}
        if store:
            env["SSL_CERT_FILE"] = "org.openssl.winstore:" if store == "windows" else str(directory / f"{store}.pem")
        if ca_dir:
            env["SSL_CERT_DIR"] = str(directory / "roots")
        if ca:
            env["MAKOTO_TLS_CA"] = pem(f"{ca}.pem")
        if mutual:
            env.update(MAKOTO_TLS_CERT=pem("client.pem"), MAKOTO_TLS_KEY=pem(f"{key}.key"))
        env.update(credentials or {})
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
        if not expected or (mode == "V" and not tls12):
            # A store setup failure before ClientHello must not pass the trust tests.
            require(names == [None if name == "127.0.0.1" else name], ("wrong SNI", names))
        if not expected:
            server_der = ssl.PEM_cert_to_DER_cert(pem(f"{leaf}.pem"))
            output += server_der + (protocol or "").encode("ascii") + b"!pong!"
        require(result.stdout == output, detail)

    case("C", name="application-auth", store="other")
    case("C", protocol=None, expected=-71)
    # The temporary issuer is absent from Windows ROOT. Neither variable
    # separately nor both together may add it to os_tls_verified (D-211).
    case("V", store=None, expected=-71)
    case("V", store="root", expected=-71)
    case("V", store=None, ca_dir=True, expected=-71)
    case("V", store="root", ca_dir=True, expected=-71)
    case("V", name="127.0.0.1", expected=-71)
    case("V", protocol=None, expected=-71)
    case("V", name="mismatch", expected=-71)
    case("V", store="other", expected=-71)
    case("V", store="windows", expected=-71)
    case("V", tls12=True, expected=-71)
    # Trust the same issuer explicitly to isolate the name and protocol checks (D-209).
    case("M", ca="root", store="windows")
    case("M", ca="root", name="mismatch", expected=-71)
    case("M", ca="root", tls12=True, expected=-71)
    case("M", ca="root", leaf="cn", name="cn.example.test", expected=-71)
    case("M", ca="root", leaf="partial", name="foo.example.test", expected=-71)
    case("M", ca="root", leaf="wildcard", name="foo.example.test")
    case("M", ca="root", leaf="wildcard", name="a.b.example.test", expected=-71)
    case("M", ca="root", store="other", mutual=True, protocol="http/1.1")
    case("M", ca="root", name="127.0.0.1")
    case("M", ca="root", protocol=None)
    # An empty trust list is refused, even with SSL_CERT_FILE naming the right root (D-208).
    case("M", expected=-22)
    case("M", ca="other", expected=-71)
    case("M", ca="root", mutual=True, key="server", expected=-22)
    case("A", ca="root", expected=-22)
    case("T", ca="root", expected=-110)
    # A malformed explicit root must not fall back to the environment.
    case("M", credentials={"MAKOTO_TLS_CA": ""}, expected=-22)
    case("M", credentials={"MAKOTO_TLS_CA": "x" * 4097}, expected=-22)
    print(f"{runs} Windows TLS loopback cases passed")


def exercise_server(binary, directory):
    def pem(name):
        return (directory / name).read_text(encoding="ascii")

    runs = 0

    def case(*, ca=None, client=False, key="server", protocols=("http/1.1", "h2"),
             expected=0, tls12=False, credentials=None):
        nonlocal runs
        runs += 1
        env = {k: v for k, v in os.environ.items() if not k.startswith("MAKOTO_TLS_")}
        env.update(MAKOTO_TLS_CERT=pem("server.pem"), MAKOTO_TLS_KEY=pem(key + ".key"))
        if ca:
            env["MAKOTO_TLS_CA"] = pem(ca + ".pem")
        env.update(credentials or {})
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.load_verify_locations(directory / "root.pem")
        if client:
            ctx.load_cert_chain(directory / "client.pem", directory / "client.key")
        if tls12:
            ctx.maximum_version = ssl.TLSVersion.TLSv1_2
        if protocols:
            ctx.set_alpn_protocols(list(protocols))
        mode = "T" if expected == -110 else "S"
        with subprocess.Popen([binary, "00000", mode, "localhost"], cwd=directory, env=env,
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
            with ThreadPoolExecutor(max_workers=1) as pool:
                try:
                    port = int(pool.submit(process.stdout.readline).result(timeout=15))
                    with socket.create_connection(("127.0.0.1", port), timeout=10) as raw:
                        if expected in (-22, -110):
                            require(not raw.recv(1), "failed handshake left stream open")
                        else:
                            try:
                                with ctx.wrap_socket(raw, server_hostname="localhost") as stream:
                                    if not expected:
                                        require(stream.version() == "TLSv1.3", stream.version())
                                        require(stream.selected_alpn_protocol() == "h2", "wrong server preference")
                                        stream.sendall(b"ping")
                                        require(stream.recv(16) == b"ping", "bad encrypted echo")
                                    else:
                                        require(not stream.recv(1), "accepted invalid handshake")
                            except (ssl.SSLError, ConnectionError):
                                if expected != -71:
                                    raise
                    process.wait(timeout=15)
                    output, errors = process.stdout.read(), process.stderr.read()
                    wanted = f"{expected}\n".encode()
                    if not expected:
                        wanted += b"h2"
                        if ca:
                            wanted += ssl.PEM_cert_to_DER_cert(pem("client.pem"))
                    require(process.returncode == 0 and output == wanted and not errors,
                            (ca, client, key, protocols, expected, process.returncode, output[:50], errors[:100]))
                finally:
                    if process.poll() is None:
                        process.kill()

    case()
    case(ca="root", client=True)
    case(ca="root", expected=-71)
    case(ca="other", client=True, expected=-71)
    case(protocols=("not-offered",), expected=-71)
    case(protocols=(), expected=-71)
    case(tls12=True, expected=-71)
    case(key="client", expected=-22)
    case(expected=-110)
    # A rejected client CA must never silently disable mutual authentication.
    case(credentials={"MAKOTO_TLS_CA": ""}, expected=-22)
    case(credentials={"MAKOTO_TLS_CA": "x" * 4097}, expected=-22)
    print(f"{runs} Windows TLS server cases passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/makoto/bin/kamotsu.exe")
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--export", type=Path)
    mode.add_argument("--trace-output", type=Path, help="run the compiled TLS history probes only")
    parser.add_argument("--lld-link", type=Path, default=Path("C:/Program Files/LLVM/bin/lld-link.exe"))
    parser.add_argument("--openssl", type=Path, help="OpenSSL 3 CLI for temporary test credentials")
    args = parser.parse_args()
    if args.trace_output:
        if not args.architecture:
            parser.error("--trace-output requires --architecture")
        os.environ.setdefault("KAMOTSU", str(args.kamotsu.resolve()))
        trace(args.architecture, Path(os.environ["MAKOTO_WINDOWS_CRYPTO"]).resolve(strict=True),
              args.trace_output, args.lld_link.resolve(strict=True))
        raise SystemExit(0)
    openssl = args.openssl or next((p for p in (
        Path("C:/Program Files/Git/mingw64/bin/openssl.exe"),
        Path("C:/Program Files/Git/usr/bin/openssl.exe")) if p.is_file()), None) or shutil.which("openssl")
    if not openssl:
        parser.error("supply an OpenSSL 3 executable with --openssl")
    # The native ZIP exporter invokes Kamotsu through the checker driver.
    tool = args.kamotsu.resolve()
    os.environ["KAMOTSU"] = str(tool)
    with tempfile.TemporaryDirectory(prefix="makoto-tls-") as tmp:
        directory = Path(tmp)
        binary = build(tool, directory, args.architecture, "tls", args.export)
        certificates(Path(openssl).resolve(), directory)
        exercise(binary, directory)
        exercise_server(binary, directory)
