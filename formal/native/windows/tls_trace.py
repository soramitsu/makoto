"""Compare the staged Windows handshake code with all bounded test histories."""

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
    from . import receipt
else:
    import receipt

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WINDOWS = ROOT / "crates/makoto-cgen/src/recipe/windows"
REPORT = "tls-trace.json"

# LLD resolves undefined symbols even for discarded COMDAT sections.
# Trap any use of the initialization, data or shutdown APIs outside the
# handshake instead of satisfying them with a second provider.
UNREACHED = """
BIO_free BIO_new_mem_buf ERR_peek_last_error EVP_PKEY_free X509_STORE_add_cert
X509_VERIFY_PARAM_set1_ip_asc X509_free i2d_X509 PEM_read_bio_X509
PEM_read_bio_PrivateKey SSL_select_next_proto SSL_set_alpn_protos
SSL_CTX_set_alpn_select_cb SSL_CTX_new SSL_CTX_free SSL_CTX_get_cert_store
SSL_set_fd SSL_CTX_set_verify SSL_CTX_use_certificate SSL_CTX_use_PrivateKey
SSL_CTX_check_private_key SSL_new SSL_set_hostflags SSL_set1_host SSL_get0_param SSL_free
SSL_read_ex SSL_write_ex SSL_ctrl SSL_CTX_ctrl TLS_server_method TLS_client_method
SSL_shutdown SSL_get_shutdown SSL_CTX_set_default_verify_paths
SSL_CTX_load_verify_store SSL_CTX_load_verify_locations SSL_get_ex_data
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
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        code = (WINDOWS / "tls.c").read_text(encoding="ascii")
        start = code.index("struct mk_tls {")
        (root / "probe_layout.h").write_text(code[start:code.index("};", start) + 2] + "\n", encoding="ascii")
        (root / "tls.obj").write_bytes(obj)

        def run(*cmd):
            return subprocess.check_output(cmd, env=env, cwd=root, timeout=60)

        run(compiler, "/nologo", "/c", "/O2", "/MT", "/std:c11", "/W4", "/WX",
            "/I.", f"/I{WINDOWS}", f"/I{provider / 'include'}", HERE / "tls_probe.c")
        run(linker, "/subsystem:console", "/opt:ref", "/wx", "/out:probe.exe",
            "tls_probe.obj", "tls.obj", "ws2_32.lib",
            *(f"/alternatename:{name}=abort" for name in UNREACHED))
        traces = run(root / "probe.exe").decode("ascii")
    result = report(arch, lock, traces)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x", encoding="ascii") as f:
        json.dump(result, f, sort_keys=True)
    print(f"{arch} matched {len(traces)} compiled handshake histories for {result['object']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", required=True, choices=("aarch64", "x86_64"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lld-link", type=Path, default=Path("C:/Program Files/LLVM/bin/lld-link.exe"))
    args = parser.parse_args()
    execute(args.architecture, Path(os.environ["MAKOTO_WINDOWS_CRYPTO"]).resolve(strict=True),
            args.output, args.lld_link.resolve(strict=True))
