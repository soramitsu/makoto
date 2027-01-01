"""Compare the pinned Base64 release with Python's RFC 4648 codecs."""

import argparse
import base64
import binascii
from collections import Counter
from itertools import islice
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
BUFFER = bytes([181]) * 1026
MAX_SIZE = (1 << 64) - 1


def encode(raw, url):
    return base64.urlsafe_b64encode(raw).rstrip(b"=") if url else base64.b64encode(raw)


def decode(text, url):
    # Python accepts some other alphabets, padding and nonzero unused bits.
    # A canonical string must also match the re-encoded bytes exactly.
    padded = text + b"=" * (-len(text) % 4) if url else text
    try:
        raw = base64.b64decode(padded, altchars=b"-_" if url else None, validate=True)
    except binascii.Error:
        return None
    return raw if encode(raw, url) == text else None


def cases(url, rng):
    # Direction, input, size of the output slice. Exercise every short tail.
    for width in (1, 2):
        for n in range(256 ** width):
            raw = n.to_bytes(width, "little")
            yield "encode", raw, 8
            yield "decode", encode(raw, url), 8

    for raw in (b"a", b"ab", b"abc", b"abcd", b"abcde", b"abcdef"):
        text = encode(raw, url)
        for i in range(len(text)):
            for byte in range(256):
                yield "decode", text[:i] + bytes([byte]) + text[i + 1:], 8

    for n in range(1025):
        raw = rng.randbytes(n)
        text = encode(raw, url)
        for op, data, size in (("encode", raw, len(text)), ("decode", text, n)):
            if len(data) <= 1024:
                for cap in sorted({0, size - 1, size, size + 1, 1024}):
                    if 0 <= cap <= 1024:
                        yield op, data, cap

    for n in range(32):
        for token in (b"=", b"==", b"===", b"====", b"\0", b" ", b"\t", b"\r\n", b"\xff", b"+", b"/", b"-", b"_"):
            yield "decode", b"A" * n + token, 1024
            yield "decode", b"A" * n + token + b"AAA", 1024
    for _ in range(4096):
        yield "decode", rng.randbytes(rng.randrange(1025)), rng.randrange(1025)


def run(binary, count, records):
    request = struct.pack("<H", count) + b"".join(records)
    return subprocess.run([binary], input=request, stdout=subprocess.PIPE, check=True).stdout


def check_buffers(binary):
    rng = random.Random(0x64EAB)
    counts = Counter()
    for url in (False, True):
        inputs = cases(url, rng)
        while batch := list(islice(inputs, 4096)):
            records = (struct.pack("<BHH", 2 * (op == "decode") + url, len(data), cap) + data
                       for op, data, cap in batch)
            output = run(binary, len(batch), records)
            offset = 0
            for op, data, cap in batch:
                result = encode(data, url) if op == "encode" else decode(data, url)
                # Encoding also reports encoded_len before calling encode.
                expected = b"%d\n" % len(result) if op == "encode" else b""
                if result is None or len(result) > cap:
                    counts["invalid" if result is None else "undersized"] += 1
                    expected += b"-\n" + BUFFER
                else:
                    counts["ok"] += 1
                    expected += b"%d\n" % len(result) + BUFFER[:1] + result + BUFFER[1 + len(result):]
                actual = output[offset:offset + len(expected)]
                if actual != expected:
                    at = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]), len(actual))
                    raise ValueError(f"{op} url={url} capacity={cap} input={data.hex()} differs at response byte {at}")
                offset += len(expected)
            if offset != len(output):
                raise ValueError("unexpected trailing data from Base64 client")
    if counts != {"ok": 276077, "invalid": 23062, "undersized": 7166}:
        raise ValueError(f"unexpected Base64 case inventory {counts}")
    print(f"Both profiles matched on {sum(counts.values()):,} calls, including "
          f"{counts['invalid']:,} invalid strings and {counts['undersized']:,} short buffers.", flush=True)


def check_sizes(binary):
    rng = random.Random(0x11464)
    sizes = set(range(1024))
    centers = [1 << k for k in range(64)] + [MAX_SIZE, MAX_SIZE // 4 * 3, MAX_SIZE * 3 // 4]
    for center in centers:
        sizes.update(x for x in range(center - 128, center + 128) if 0 <= x <= MAX_SIZE)
    sizes.update(rng.randrange(1 << 64) for _ in range(30000))
    ordered = sorted(sizes)
    output = run(binary, len(ordered), (n.to_bytes(8, "big") for n in ordered))
    rows = output.splitlines()
    if len(rows) != 2 * len(ordered):
        raise ValueError(f"expected {2 * len(ordered)} size results, received {len(rows)}")
    for i, n in enumerate(ordered):
        for url, length in enumerate((4 * ((n + 2) // 3), (n * 8 + 5) // 6)):
            expected = b"-" if length > MAX_SIZE else str(length).encode()
            if rows[2 * i + url] != expected:
                raise ValueError(f"encoded_len({n}, url={bool(url)}) expected {expected!r}, got {rows[2*i+url]!r}")
    print(f"Both profiles matched on {len(rows):,} length queries, including overflow boundaries.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=LIBRARIES.parent / "target/makoto/bin/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-base64-") as tmp:
        work = Path(tmp).resolve()
        # The compiler starts the programs in libexec beside its directory.
        compiler = work / "compiler/bin/kamotsu"
        compiler.parent.mkdir(parents=True)
        shutil.copy2(args.kamotsu, compiler)
        compiler.chmod(0o555)
        shutil.copytree(args.kamotsu.resolve().parent.parent / "libexec", work / "compiler/libexec")
        root = work / "packages"
        subprocess.run([sys.executable, "-B", LIBRARIES / "checkout.py", "--export-release", "base64", root],
                       check=True)
        env = dict(os.environ, HOME=str(work), ELAN_HOME=str(work / "absent"), KAMOTSU_EVIDENCE_CACHE="off",
                   PATH="/usr/bin:/bin:/usr/sbin:/sbin")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        if any(shutil.which(tool, path=env["PATH"]) for tool in ("lean", "elan")):
            raise RuntimeError("Lean or elan visible during native qualification")
        for name, binary, check in (("client", "b64_probe", check_buffers), ("sizes", "b64_sizes", check_sizes)):
            package = root / name
            shutil.copytree(HERE / name, package, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            subprocess.run([compiler, "--package", package, "build"], env=env, check=True)
            check(package / "target/debug" / binary)


if __name__ == "__main__":
    main()
