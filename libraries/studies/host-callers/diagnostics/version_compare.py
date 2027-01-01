"""Check UnsupportedVersion diagnostics against the pinned code and a separate compact encoder."""
import argparse
import ctypes as ct
import hashlib
from pathlib import Path
import shutil
import tempfile

if __package__:
    from .signature import compact
    from .wire_compare import Buffer, Word, compile_library
else:
    from signature import compact
    from wire_compare import Buffer, Word, compile_library
from libraries import checkout
from libraries.studies.qualification import (isolated_env, private_compiler, qualify_export,
                                             reject_zero_weights, require)
from report import inventory

LIBRARIES = Path(checkout.__file__).resolve().parent
TREE = "sha256:b4de62c0a14c009ac4742026596eb07c222f8cb374b34addf3ff6f4b2edece98"
MAX = (1 << 64) - 1


def prepare(trial, work):
    for name in ("norito", "sha2", "simdutf8", "iroha_version"):
        shutil.copytree(trial / name, work / name, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    package = work / "iroha_version"
    manifest = package / "Kamotsu.toml"
    manifest.write_text(manifest.read_text().replace('makoto = "0.1.0"',
                                                     'makoto = "0.2.0"\nproof_profile = "makoto-linear/4"'))
    require(inventory(work)[2] == TREE, "Review the version package and all three dependencies")
    return package


def add_prior(package, prior):
    """Add only the two original entry points, sharing the original raw reader and writer."""
    src = package / "src"
    old = (prior / "src/version_diagnostic.mkt").read_bytes()
    require(hashlib.sha256(old).hexdigest() == "fc18860680f5af82ac6d1bcdfed9bddf9b1b6f02966e7ea5d20b9ecd9a5133fa",
            "Unexpected prior version diagnostic source")
    old = old.decode()
    body = src / "version_diagnostic.mkt"
    spec = src / "version_diagnostic.spec.mkt"
    for action in ("read", "write"):
        name = action + "_unsupported"
        start = old.index("pub fn " + name)
        original = old[start:old.index("\n}", start) + 2]
        # The last postcondition is the pre-existing bounds contract. Keep it
        # for the paired examples, independent of the new short-header rules.
        signature = original[:original.index(" {")]
        text = spec.read_text()
        begin = text.index(signature)
        end = text.index(";", begin)
        bounds = text.rindex("    ensures match result", begin, end)
        declaration = signature + "\n" + text[bounds:end + 1]
        alias = "prior_" + action
        body.write_text(body.read_text() + "\n" + original.replace(name, alias) + "\n")
        examples = [name + part.split(";", 1)[0] + ";" for part in text.split("example " + name)[1:]]
        require(len(examples) == 2, f"Expected paired examples for {name}")
        added = [declaration, *("example " + example for example in examples)]
        spec.write_text(text + "\n" + "\n".join(added).replace(name, alias) + "\n")


class Span(ct.Structure):
    _fields_ = [("start", ct.c_uint64), ("end", ct.c_uint64)]


class Diagnostic(ct.Structure):
    _fields_ = [("version", ct.c_uint8), ("raw", Span)]


class Decoded(ct.Structure):
    _fields_ = [("tag", ct.c_uint8), ("value", Diagnostic)]


def header(n, version):
    # Build the inner counted vector, then delimit each field from the inside out.
    vector = n.to_bytes(8, "little")
    raw = (1).to_bytes(4, "little") + compact(n + len(vector)) + vector
    return compact(1) + bytes([version]) + compact(n + len(raw)) + raw


def guarded(data):
    array = (ct.c_uint8 * (len(data) + 16)).from_buffer_copy(b"\x93" * 8 + data + b"\x65" * 8)
    arg = Buffer(ct.cast(ct.byref(array, 8), ct.POINTER(ct.c_uint8)), len(data))
    return array, arg


def readers():
    def offset(wire, start=3):
        return b"\x8a" * start + wire + b"\x5a", start, start + len(wire)

    for n in (*range(131), 255, 256, 257, *range(16366, 16380)):
        data = bytes(i % 256 for i in range(n))
        frame = header(n, n % 256) + data
        yield frame, 0, len(frame)
        yield offset(frame)
        yield offset(frame + b"\x00")
        for stop in range(len(frame) if n < 131 else len(frame) - n + 1):
            yield frame, 0, stop
        if n in (0, 3, 114, 115, 120):
            for index in range(len(frame) - n):
                for value in range(256):
                    if value != frame[index]:
                        yield offset(frame[:index] + bytes([value]) + frame[index + 1:])
    # Non-minimal lengths, including a non-minimal inner field with a valid outer length.
    good = header(0, 255)
    for i in (0, 2, 7):
        wire = bytearray(good)
        if i == 7:
            wire[2] += 1
        wire[i:i + 1] = bytes([128 + wire[i], 0])
        yield offset(wire)
    for start, end in ((1, 0), (0, 17), (MAX, 0), (MAX, MAX), (0, MAX)):
        yield good, start, end


def writers():
    for n in (*range(131), 255, 256, 257, *range(16366, 16380)):
        data = bytes(i % 256 for i in range(n))
        size = n + len(header(n, 0))
        yield data, 0, n, 0, 0, size
        for capacity in (0, 3, 3 + size - 1, 3 + size, 3 + size + 5):
            yield b"\x42" + data + b"\x70", 1, n + 1, n % 256, 3, capacity
        if n in (0, 114, 115):
            for version in range(256):
                yield data, 0, n, version, 1, size + 2
            for capacity in range(size):
                yield data, 0, n, 255, 0, capacity
    for start, end, at in ((2, 1, 0), (1, 5, 0), (MAX, 0, 1), (0, MAX, 0), (0, 0, MAX)):
        yield b"data", start, end, 5, at, 64


def expected_read(data, start, end):
    """Invert the encoder by size. The header has 14 fixed bytes and two 1–10 byte lengths."""
    if start + 16 <= end <= len(data):
        version = data[start + 1]
        for width in range(16, min(34, end - start) + 1):
            if data[start:start + width] == header(end - start - width, version):
                return version, start + width, end
    return None


def run(lib):
    prefix = "makoto_13iroha_version_18version_diagnostic_"
    read_count = write_count = 0
    for read, write in (("prior_read", "prior_write"), ("read_unsupported", "write_unsupported")):
        decode = getattr(lib, prefix + read)
        decode.argtypes = [ct.POINTER(Buffer), Span]
        decode.restype = Decoded
        encode = getattr(lib, prefix + write)
        encode.argtypes = [ct.POINTER(Buffer), ct.c_uint64, ct.POINTER(Buffer), Diagnostic]
        encode.restype = Word
        for read_count, (data, start, end) in enumerate(readers(), 1):
            expected = expected_read(data, start, end)
            array, buf = guarded(data)
            before = bytes(array), bytes(buf)
            out = decode(ct.byref(buf), Span(start, end))
            actual = (out.value.version, out.value.raw.start, out.value.raw.end) if out.tag else None
            require(out.tag in (0, 1) and actual == expected and before == (bytes(array), bytes(buf)),
                    f"{read} case {read_count}, expected {expected}, got {actual}")
        for write_count, (data, start, end, version, at, capacity) in enumerate(writers(), 1):
            array, buf = guarded(data)
            dest, target = guarded(b"\xaa" * capacity)
            before = bytes(array), bytes(buf), bytes(target)
            expected = bytearray(dest)
            finish = None
            if start <= end <= len(data):
                wire = header(end - start, version) + data[start:end]
                if at + len(wire) <= capacity:
                    finish = at + len(wire)
                    expected[8 + at:8 + finish] = wire
            out = encode(ct.byref(target), at, ct.byref(buf), Diagnostic(version, Span(start, end)))
            actual = out.value if out.tag else None
            require(out.tag in (0, 1) and actual == finish and bytes(dest) == expected
                    and before == (bytes(array), bytes(buf), bytes(target)),
                    f"{write} case {write_count}, expected {finish}, got {actual}")
        require((read_count, write_count) == (32592, 1939),
                f"Review the diagnostic comparison inventory for {read} and {write}")
    print(f"Prior and current diagnostics matched {read_count} reads and {write_count} writes each", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--prior", type=Path, help="unmodified iroha_version package")
    parser.add_argument("--makotoc", type=Path, default=LIBRARIES.parent / "target/makoto/bin/makotoc")
    parser.add_argument("--kamotsu", type=Path, help="also qualify the isolated version library")
    parser.add_argument("--sanitize", action="store_true", help="include native, ASan and TSan tests")
    args = parser.parse_args()
    if args.sanitize and not args.kamotsu:
        parser.error("--sanitize requires --kamotsu")
    require(ct.sizeof(ct.c_size_t) == 8, "Expected the 64-bit library ABI")
    trial = args.export.resolve()
    name, _, tree = inventory(trial)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-version-") as tmp:
        work = Path(tmp).resolve()
        package = prepare(trial, work / "compare")
        prior = args.prior
        if prior is None:
            pins = checkout.load_export_sources(LIBRARIES)
            checkout.export_package(LIBRARIES, work, "iroha_version", pins["iroha_version"], None)
            prior = work / "iroha_version"
        add_prior(package, prior)
        run(compile_library(args.makotoc, package, isolated_env(package.parent)))
        if args.kamotsu:
            # Keep the comparison entry points out of the actual library and its receipt.
            package = prepare(trial, work / "release")
            tool = private_compiler(args.kamotsu, work)
            env = isolated_env(package.parent)
            qualify_export(tool, package, env, goals=3128, cases=226, profile="makoto-linear/4",
                           capabilities=[], native=args.sanitize, sanitize=args.sanitize)
            reject_zero_weights(tool, package, env, "version_diagnostic::read_unsupported#s50.bounds.1")


if __name__ == "__main__":
    main()
