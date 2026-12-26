"""Check the staged retry loop and exercise bounded Windows handshake histories."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if __package__:
    from . import receipt, tls_retry
else:
    import receipt
    import tls_retry

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WINDOWS = ROOT / "crates/makoto-cgen/src/recipe/windows"
REPORT = "tls-trace.json"

# LLD resolves undefined symbols even for discarded COMDAT sections.
# Trap unused APIs outside the tested setup and handshake paths.
UNREACHED = """
ERR_peek_last_error X509_STORE_add_cert
X509_VERIFY_PARAM_set1_ip_asc i2d_X509 PEM_read_bio_X509
PEM_read_bio_PrivateKey SSL_select_next_proto SSL_CTX_set_alpn_select_cb
SSL_CTX_get_cert_store SSL_CTX_use_certificate SSL_CTX_use_PrivateKey
SSL_CTX_check_private_key SSL_get0_param SSL_read_ex SSL_write_ex
SSL_shutdown SSL_get_shutdown SSL_get_ex_data
""".split()


def admitted(mode, mask):
    auth, peer, valid, offered, selected, match = (bool(mask & (1 << n)) for n in reversed(range(6)))
    negotiated = offered and selected and match
    if mode == 0:
        return peer and negotiated
    if mode in (1, 2):
        return peer and valid and (not selected or negotiated)
    return (not auth or (peer and valid)) and (negotiated or (not offered and not selected))


def expected():
    # The Linux proof host checks this decision table and the terminal
    # cases after any ready prefix against Tls.lean.
    return "".join((("S" if admitted(m, mask) else "F") + "FCCTT") * 31
                   for m in range(4) for mask in range(64))


def changed_store(obj):
    # The probe must observe the object's literal, even with MSVC string
    # pooling enabled. Change one byte in a disposable copy after pinning.
    uri = b"org.openssl.winstore:\0"
    if obj.count(uri) != 1:
        raise ValueError("expected one Windows ROOT URI")
    return obj.replace(uri, b"org.openssl.winstorX:\0")


def report(arch, lock, traces):
    lines = lock.decode("ascii").splitlines()
    if lines[:2] != ["makoto.windows-provider.v1", arch + "-pc-windows-msvc"]:
        raise ValueError("wrong provider for this TLS trace")
    pins = dict(line.split() for line in lines[2:])
    if len(pins) != len(lines) - 2 or not re.fullmatch("sha256:[0-9a-f]{64}", pins.get("lib/tls.obj", "")):
        raise ValueError("duplicate provider entry or missing TLS object")
    for name in ("tls.c", "tls.h"):
        if pins.get(name) != receipt.digest("tool", (WINDOWS / name).read_bytes()):
            raise ValueError("unexpected TLS bridge source")
    if traces != expected():
        raise ValueError("TLS handshake differs from the model")
    return dict(schema="makoto.windows.tls-traces.v1", arch=arch, object=pins["lib/tls.obj"],
                provider=receipt.digest("tool", lock), traces=traces)


def execute(arch, provider, output, linker):
    sys.path.insert(0, str(ROOT / "scripts/windows-crypto"))
    from build import msvc_environment
    env = msvc_environment(arch)
    compiler = shutil.which("cl.exe", path=env["PATH"])
    lock = (provider / "provider.lock").read_bytes()
    obj = (provider / "lib/tls.obj").read_bytes()
    if receipt.digest("tool", obj) != report(arch, lock, expected())["object"]:
        raise ValueError("staged TLS object changed")
    tls_retry.check(arch, obj)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        code = (WINDOWS / "tls.c").read_text(encoding="ascii")
        start = code.index("struct mk_tls {")
        (root / "probe_layout.h").write_text(code[start:code.index("};", start) + 2] + "\n", encoding="ascii")

        def run(*cmd):
            subprocess.run(cmd, env=env, cwd=root, timeout=60, check=True)

        def link(name, data):
            (root / f"{name}.obj").write_bytes(data)
            run(linker, "/subsystem:console", "/opt:ref", "/wx", f"/out:{name}.exe",
                "tls_probe.obj", f"{name}.obj", "ws2_32.lib",
                *(f"/alternatename:{symbol}=abort" for symbol in UNREACHED))
            return root / f"{name}.exe"

        run(compiler, "/nologo", "/c", "/O2", "/MT", "/std:c11", "/W4", "/WX",
            "/I.", f"/I{WINDOWS}", f"/I{provider / 'include'}", HERE / "tls_probe.c")
        traces = subprocess.check_output([link("tls", obj)], env=env, cwd=root, timeout=60).decode("ascii")
        bad = subprocess.run([link("changed", changed_store(obj))], env=env, cwd=root,
                             timeout=60, capture_output=True)
        if bad.returncode != 2 or bad.stdout or bad.stderr.strip() != b"unexpected Windows ROOT URI":
            raise ValueError("TLS probe did not reject the changed Windows ROOT URI")
    result = report(arch, lock, traces)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x", encoding="ascii") as f:
        json.dump(result, f, sort_keys=True)
    print(f"{arch} matched the ROOT setup checks and {len(traces)} compiled handshake histories "
          f"for {result['object']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", required=True, choices=("aarch64", "x86_64"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lld-link", type=Path, default=Path("C:/Program Files/LLVM/bin/lld-link.exe"))
    args = parser.parse_args()
    execute(args.architecture, Path(os.environ["MAKOTO_WINDOWS_CRYPTO"]).resolve(strict=True),
            args.output, args.lld_link.resolve(strict=True))
