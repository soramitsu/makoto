"""Qualify the Argon2 model against the host and pinned OpenSSL C expressions."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import struct
import subprocess
import tarfile
import tempfile

from native_io import kernel32
from sdk_abi import WINDOWS


HERE = Path(__file__).resolve().parent
HOST = WINDOWS.parents[1] / "host_crypto.c"
CACHE = HERE.parents[2] / "target/windows-crypto/sources"
HOST_FUNCTION = "dec696738337d68a1b196609ec42ac531cee68167eca75dab5cbe085da34f865"
OPENSSL_C = "187071061b26d62d3d4e42e56295ae0beee83780123a4e119e44892d3da28dfd"


def checked(data, digest, what):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"review changed {what} before qualifying the Argon2 model")
    return data


def provider():
    pin = json.loads((WINDOWS / "providers.json").read_bytes())["openssl"]
    path = CACHE / pin["url"].split("/")[-1]
    data = checked(path.read_bytes(), pin["sha256"], path.name)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as source:
        name = f"openssl-{pin['version']}/providers/implementations/kdfs/argon2.c"
        return checked(source.extractfile(name).read(), OPENSSL_C, name).decode()


def section(text, first, after):
    start = text.index(first)
    return text[start:text.index(after, start)]


def guard():
    source = section(HOST.read_text(encoding="utf-8"), "int64_t mk_os_argon2id(", "#ifdef MK_BLS")
    checked(source.encode(), HOST_FUNCTION, HOST.name)
    return section(source, "if (cap < 32", "uint32_t version")


def check_schedule(macros, lean):
    calls = re.findall(r"G\((v\d+(?:,\s*v\d+){3})\);", macros)
    steps = re.findall(r"let ⟨(v[\d,v]+)⟩ := f ⟨(v[\d,v]+)⟩", lean)
    indices = [call.replace(" ", "") for call in calls]
    if len(indices) != 8 or steps != [(args, args) for args in indices]:
        raise ValueError("provider and Lean permutations differ")


def permutation(words):
    """RFC 9106 §3.6, arbitrary precision arithmetic and cyclic row shifts."""
    state = list(words)
    for skew in (0, 1):
        for col in range(4):
            i, j, k, l = (4 * row + (col + row * skew) % 4 for row in range(4))
            for r in (32, 24, 16, 63):
                a, b = state[i], state[j]
                state[i] = (a + b + 2 * (a % 2**32) * (b % 2**32)) % 2**64
                high, low = divmod(state[l] ^ state[i], 2**r)
                state[l] = low * 2**(64 - r) + high
                i, j, k, l = k, l, i, j
    return state


def vectors():
    yield [0] * 16
    yield [2**64 - 1] * 16
    yield list(range(16))
    yield [1 << (4 * i) for i in range(16)]
    for i in range(32):
        yield struct.unpack("<16Q", hashlib.shake_256(bytes([i])).digest(128))


def sizes():
    for p in (0, 1, 2, 3, 257, 0xffffff, 0x1000000, 0x20000000, 0xffffffff):
        for t in (0, 1, 0xffffffff):
            limits = (0, 8 * p - 1, 8 * p, 12 * p - 1, 12 * p, 0xffffffff)
            for m in sorted({x % 2**32 for x in limits}):
                seg = m // (4 * p) if t and 0 < p < 2**24 and m >= 8 * p else 0
                yield m, t, p, seg, seg * 4, seg * 4 * p


def probe(source):
    macros = section(source, "#undef G\n", "#undef PERMUTATION_P_COLUMN")
    check_schedule(macros, (HERE / "Argon2.lean").read_text(encoding="utf-8"))
    helpers = section(source, "static ossl_inline uint64_t rotr64(const uint64_t w, const unsigned int c)\n{",
                      "static void init_block_value")
    layout = section(source, "memory_blocks = ctx->m_cost;", "if (initialize(ctx)")
    points = section(source, "#define ARGON2_SYNC_POINTS", "\n")

    def row(values):
        return "{" + ",".join(f"0x{x:x}ULL" for x in values) + "}"

    inputs = ",\n".join(row([*v, *permutation(v)]) for v in vectors())
    costs = ",\n".join(map(row, sizes()))
    template = (HERE / "argon2_probe.c").read_text(encoding="utf-8")
    for name, value in (("PROVIDER", "\n".join((points, helpers, macros))), ("GUARD", guard()),
                        ("LAYOUT", layout), ("INPUTS", inputs), ("COSTS", costs)):
        template = template.replace(f"/* {name} */", value)
    return template


def check(clang, arch):
    kernel32(arch)
    linker = clang.with_name("lld-link.exe")
    target = "/machine:" + {"x86_64": "x64", "aarch64": "arm64"}[arch]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)

        def run(*args):
            subprocess.run(args, cwd=directory, check=True, timeout=30)

        (directory / "test.c").write_text(probe(provider()), encoding="ascii")
        run(clang, "--no-default-config", f"--target={arch}-pc-windows-msvc", "-O3", "-std=c11",
            "-ffreestanding", "-nostdinc", "-I", WINDOWS / "include", "-Wall", "-Wextra",
            "-Werror", "-c", "test.c", "-o", "test.obj")
        run(linker, "/lib", target, f"/def:{WINDOWS / 'kernel32.def'}", "/out:kernel32.lib")
        run(linker, target, "/nodefaultlib", "/entry:probe", "/subsystem:console", "/WX",
            "/out:probe.exe", "test.obj", "kernel32.lib")
        run(directory / "probe.exe")
    print(f"{arch} Argon2 matched {len(list(sizes()))} cost cases and {len(list(vectors()))} permutations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"), required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    options = parser.parse_args()
    try:
        check(options.clang.resolve(), options.architecture)
    except (ValueError, OSError, subprocess.SubprocessError, tarfile.TarError, KeyError) as error:
        parser.exit(1, f"Argon2 check failed: {error}\n")
