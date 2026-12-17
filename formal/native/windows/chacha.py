"""Check the portable ChaCha20 source and its in-place Lean schedule."""

import hashlib
import json
from pathlib import Path
import re
import tarfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SRC = ROOT / "crates/makoto-cgen/src"
TOOLS = ROOT / "scripts/windows-crypto"
PROVIDER_C = "6bff8a2e69892124567ebf1ca3905918240d25eae6e1728a514aea6603c2a660"
HOST_FUNCTION = "075723da8d63283a65fce122a3e14c633a48b401f3bfbc8b47528680ed03d271"


def check_hash(raw, expected, label):
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"review changed {label} before qualifying the ChaCha20 model")


def portable_core():
    pin = json.loads((SRC / "recipe/windows/providers.json").read_bytes())["openssl"]
    file = ROOT / "target/windows-crypto/sources" / pin["url"].split("/")[-1]
    with file.open("rb") as handle:
        if hashlib.file_digest(handle, "sha256").hexdigest() != pin["sha256"]:
            raise ValueError("wrong OpenSSL archive")
        handle.seek(0)
        with tarfile.open(fileobj=handle, mode="r:gz") as archive:
            name = f"openssl-{pin['version']}/crypto/chacha/chacha_enc.c"
            raw = archive.extractfile(name).read()
    check_hash(raw, PROVIDER_C, name)
    return raw.decode("ascii")


def guard():
    src = (SRC / "host_crypto.c").read_text(encoding="utf-8")
    wrapper = src[src.index("static int64_t chacha("):src.index("#undef AEAD_PARAMETERS")]
    check_hash(wrapper.encode(), HOST_FUNCTION, "host_crypto.c")
    return wrapper[wrapper.index("if (keylen"):wrapper.index("EVP_CIPHER_CTX *ctx")]


def check_schedule(c, lean):
    """Reconstruct the word update order from the pinned macro and call sites."""
    macro = c[c.index("#define QUARTERROUND"):c.index("static void chacha20_core")]
    initialized = set()
    updates = []

    def read(register):
        return register if register in initialized else "q." + register

    for a, b, d, x, y, r in re.findall(
            r"x\[(\w)\] \+= x\[(\w)\], x\[(\w)\] = ROTATE\(\(x\[(\w)\] \^ x\[(\w)\]\), (\d+)\)",
            macro):
        updates.append(f"let {a} := {read(a)} + {read(b)}")
        initialized.add(a)
        updates.append(f"let {d} := rot ({read(x)} ^^^ {read(y)}) {r}")
        initialized.add(d)
    provider = lean.split("namespace Provider\n", 1)[1]
    quarter = provider[provider.index("def quarter"):provider.index("def schedule")]
    if len(updates) != 8 or updates != re.findall(r"  (let .*)", quarter):
        raise ValueError("ChaCha20 quarter round differs")

    calls = re.findall(r"QUARTERROUND\(([\d, ]+)\);", c)
    expected = [",".join("v" + n.strip() for n in call.split(",")) for call in calls]
    actual = re.findall(r"let ⟨([v\d,]+)⟩ := f ⟨([v\d,]+)⟩", provider)
    if (len(expected) != 8 or actual != [(args, args) for args in expected]
            or "for (i = 20; i > 0; i -= 2)" not in c or "loop 20 m" not in provider):
        raise ValueError("ChaCha20 double round differs")


if __name__ == "__main__":
    guard()
    core = portable_core()
    model = (HERE / "ChaCha.lean").read_text(encoding="utf-8")
    check_schedule(core, model)
    for before, after in (("x[a] += x[b]", "x[a] += x[c]"),
                          ("QUARTERROUND(0, 4, 8, 12);", "QUARTERROUND(1, 4, 8, 12);"),
                          ("i = 20", "i = 18")):
        try:
            check_schedule(core.replace(before, after, 1), model)
        except ValueError:
            continue
        raise ValueError(f"accepted changed ChaCha20 source at {before}")
    print("OpenSSL ChaCha20 quarter round, schedule and loop count match Lean. Rejected all three edits.")
