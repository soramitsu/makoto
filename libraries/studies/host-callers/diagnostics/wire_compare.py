"""Compare compiled original and revised signature and transaction option readers."""
import argparse
from collections import Counter
from pathlib import Path
from random import Random
import ctypes as ct
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
if __package__:
    from .signature import compact, encode, vectors
else:
    from signature import compact, encode, vectors
from libraries import checkout
from libraries.studies.qualification import isolated_env, qualify_export, reject_zero_weights, require
from report import inventory

LIBRARIES = Path(checkout.__file__).resolve().parent
MANIFEST = """[package]
name = "wire"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["signed_payload", "transaction"]

[dependencies]
norito = { path = "../norito" }
"""


class Buffer(ct.Structure):
    _fields_ = [("data", ct.POINTER(ct.c_uint8)), ("length", ct.c_uint64)]


class Signature(ct.Structure):
    _fields_ = [("tag", ct.c_uint8), ("value", ct.c_uint8 * 64)]


def signature_cases():
    for wire, expected in vectors():
        yield "boundary", wire, expected
    original = bytes((157 * i + 3) % 256 for i in range(64))
    wire = encode(original)
    for pos in range(len(wire)):
        for b in range(256):
            if wire[pos] == b:
                continue
            changed = bytearray(wire)
            changed[pos] = b
            if pos >= 11 and pos % 2:
                sig = bytearray(original)
                sig[(pos - 11) // 2] = b
                yield "substitution", bytes(changed), bytes(sig)
            else:
                yield "substitution", bytes(changed), None
    rng = Random(230636)
    for _ in range(2048):
        raw = rng.randbytes(64)
        yield "random", encode(raw), raw
        n = rng.choice((0, 1, 2, 137, 138, 139, 511, 4096))
        damaged = b"\xff" + rng.randbytes(n)
        yield "random", damaged, None


class Word(ct.Structure):
    _fields_ = [("tag", ct.c_uint8), ("value", ct.c_uint64)]


def option_cases(layout, width):
    """Encode a present value from its bytes. Surround the field to test exclusive ends."""
    def present(raw):
        length = len(raw).to_bytes(8, "little") if layout == 0 else compact(len(raw))
        return b"\x01" + length + raw

    def field(data, expected):
        return b"\x42\x22" + data + b"\x7a", 2, 2 + len(data), expected

    maximum = (1 << 64) - 1
    for data in (b"", b"\x00\x00", b"\x01", b"\x02", b"\xff"):
        yield field(data, None)
    yield field(b"\x00", 0)
    yield b"\x00", 0, 1, 0
    yield b"\x00", maximum, 0, None
    yield b"\x00", 0, maximum, None
    yield b"\x00", 1, 0, None
    for size in range(10):
        raw = b"\x11" * size
        expected = int.from_bytes(raw, "little") if width == size and size in (2, 4, 8) else None
        yield field(present(raw), expected)
    if width not in (2, 4, 8):
        return

    # Exercise every possible byte separately, including the forbidden present zero.
    for pos in range(width):
        for value in range(256):
            raw = bytearray(width)
            raw[pos] = value
            yield field(present(raw), int.from_bytes(raw, "little") or None)

    # Change each tag and length byte to every other value while retaining the body.
    good = present(bytes(range(1, width + 1)))
    for pos in range(len(good) - width):
        for value in range(256):
            if value != good[pos]:
                damaged = bytearray(good)
                damaged[pos] = value
                yield field(damaged, None)
    if layout != 0:
        # Nonminimal, unterminated and overflowing compact lengths.
        for prefix in (bytes([128 + width, 0]), b"\x80" * 10, b"\xff" * 9 + b"\x02"):
            yield field(b"\x01" + prefix + good[-width:], None)
    high = 1 << (8 * width - 1)
    for n in (0, 1, high - 1, high, 2 * high - 1, int.from_bytes(good[-width:], "little")):
        raw = present(n.to_bytes(width, "little"))
        wire, start, end, expected = field(raw, n or None)
        yield raw, 0, len(raw), expected
        yield wire, start, end, expected
        yield wire, start, end + 1, None
        for stop in range(start, end):
            yield wire, start, stop, None
    rng = Random(230636 + layout * 10 + width)
    for _ in range(1024):
        raw = rng.randbytes(width)
        n = int.from_bytes(raw, "little")
        yield field(present(raw), n or None)
        yield field(present(raw + b"\x00"), None)


def decoders(lib, module, args, result):
    functions = {}
    for name in ("current", "prior"):
        fn = getattr(lib, f"makoto_4wire_{len(module)}{module}_{name}")
        fn.argtypes = [ct.POINTER(Buffer), *args]
        fn.restype = result
        functions[name] = fn
    return functions


def compare(functions, case, wire, expected, *args):
    guarded = b"\x34" * 8 + wire + b"\xfa" * 8
    array = (ct.c_uint8 * len(guarded)).from_buffer_copy(guarded)
    buf = Buffer(ct.cast(ct.byref(array, 8), ct.POINTER(ct.c_uint8)), len(wire))
    view = bytes(buf)
    for name, fn in functions.items():
        result = fn(ct.byref(buf), *args)
        if result.tag != (expected is not None):
            raise ValueError(f"{case}, wrong option tag from {name}")
        if expected is not None:
            actual = bytes(result.value) if isinstance(expected, bytes) else result.value
            if actual != expected:
                raise ValueError(f"{case}, wrong result from {name}")
        if bytes(array) != guarded or bytes(buf) != view:
            raise ValueError(f"{case}, altered input in {name}")


def run(lib):
    signatures = decoders(lib, "signed_payload", [], Signature)
    counts = Counter()
    for i, (kind, wire, expected) in enumerate(signature_cases()):
        compare(signatures, f"signature case {i} {kind}", wire, expected)
        counts[kind + ("_rejected" if expected is None else "_accepted")] += 1
    if counts != {"boundary_rejected": 423, "boundary_accepted": 68, "substitution_rejected": 18870,
                  "substitution_accepted": 16320, "random_rejected": 2048, "random_accepted": 2048}:
        raise ValueError(f"Unexpected signature coverage {counts}")
    print(json.dumps(counts, sort_keys=True))
    print(f"Both signature decoders matched all {sum(counts.values())} cases")

    args = [ct.c_uint64, ct.c_uint64, ct.c_uint8, ct.c_uint64]
    options = decoders(lib, "transaction", args, Word)
    counts = Counter()
    for layout, label in enumerate(("Fixed", "Compact", "Dense")):
        for width in (*range(10), (1 << 64) - 1):
            for i, (wire, start, end, expected) in enumerate(option_cases(layout, width)):
                compare(options, f"{label} width {width} case {i}", wire, expected, start, end, layout, width)
                kind = "rejected" if expected is None else "absent" if expected == 0 else "present"
                counts[f"{label}_{kind}"] += 1
    if counts != {
        "Fixed_rejected": 10436, "Fixed_present": 6675, "Fixed_absent": 22,
        "Compact_rejected": 4964, "Compact_present": 6675, "Compact_absent": 22,
        "Dense_rejected": 4964, "Dense_present": 6675, "Dense_absent": 22,
    }:
        raise ValueError(f"Unexpected option coverage {counts}")
    print(json.dumps(counts, sort_keys=True))
    print(f"Both option decoders matched all {sum(counts.values())} cases")


ORIGINALS = {
    "signed_payload": "f3462aac93c4b4f5904eed179097dff26b7c8d84cf993f3cf8b3ebef044d4373",
    "transaction": "0a6ca53e55e7af59f52540591b68a911f9f6d3af0ce8430097bab9aa0ee0f6b0",
}


def read_original(prior, module):
    raw = (prior / f"src/{module}.mkt").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ORIGINALS[module], f"Review the original {module} source")
    return raw.decode()


def section(text, start, stop):
    first = text.index(start)
    return text[first:text.index(stop, first)]


def prepare_signatures(source, prior, out):
    current = (source / "signed_payload.mkt").read_text()
    tests = current[current.index("#[test]\nfn compact_signature_requires_exact_sequence()"):]
    spec = (source / "signed_payload.spec.mkt").read_text()
    baseline = read_original(prior, "signed_payload")
    current = section(current, "// The only canonical compact representation", "pub fn verify")
    spec = section(spec, "// A compact field contains", "/// Check the compact TransactionSignature").rstrip() + "\n"
    original = section(baseline, "fn decode_signature", "pub fn verify")
    header = "fn decode_signature(data: &[u8]) -> Option<[u8; 64]>"
    require(original.startswith(header + " {"), "Review the previous signature decoder")
    original = original.replace(header + " {", header.replace("decode_signature", "original") +
                                "\n    ensures data.len() == 0 ==> result == None\n{")
    body = "use payload::Layout;\n\n" + original + current + tests + "\n"
    for name, item in (("current", "decode_signature"), ("prior", "original")):
        declaration = f"pub fn {name}(data: &[u8]) -> Option<[u8; 64]>"
        body += declaration + " {\n    " + item + "(&data)\n}\n\n"
        spec += "\n" + declaration + "\n    ensures data.len() == 0 ==> result == None;\n"
        spec += f"example {name}([]) == None;\nexample {name}([]) != Some([0u8; 64]);\n"
    (out / "signed_payload.mkt").write_text(body.rstrip() + "\n")
    (out / "signed_payload.spec.mkt").write_text(spec)
    shutil.copyfile(source / "signed_payload.proof.mkt", out / "signed_payload.proof.mkt")


def prepare_options(source, prior, out):
    current = (source / "transaction.mkt").read_text()
    test = section(current, "#[test]\nfn option_boundaries()", "#[test]\nfn field_count_and_frame_identity()")
    current = section(current, "// A present nonce", "fn timing_fields")
    baseline = read_original(prior, "transaction")
    original = section(baseline, "fn optional_nonzero", "fn timing_fields")
    original = original.replace("fn optional_nonzero(", "fn original(")
    original = original.replace("-> Option<u64> {",
                                "-> Option<u64>\n    ensures data.len() == 0 ==> result == None\n{")
    body = "use payload::Layout;\n\n" + original + current + test
    spec = ""
    for name, item in (("current", "optional_nonzero"), ("prior", "original")):
        declaration = f"pub fn {name}(data: &[u8], start: usize, end: usize, tag: u8, width: usize) -> Option<u64>"
        body += declaration + """ {
    let layout = if tag == 0 { Layout::Fixed } else if tag == 1 { Layout::Compact } else { Layout::Dense };
    """ + item + """(&data, start, end, layout, width)
}

"""
        spec += declaration + "\n    ensures data.len() == 0 ==> result == None;\n"
        spec += f"example {name}([], 0, 0, 1, 4) == None;\nexample {name}([], 0, 0, 1, 4) != Some(0);\n\n"
    (out / "transaction.mkt").write_text(body.rstrip() + "\n")
    (out / "transaction.spec.mkt").write_text(spec.rstrip() + "\n")


def prepare(trial, prior, work):
    """Only rename private originals and add empty-input postconditions for wrapper examples."""
    for name in ("norito", "sha2", "simdutf8"):
        shutil.copytree(trial / name, work / name, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    source = trial / "iroha_data_model/src"
    package = work / "wire"
    out = package / "src"
    out.mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(MANIFEST)
    prepare_signatures(source, prior, out)
    prepare_options(source, prior, out)
    return package


def compile_library(compiler, package, env):
    """Compile the checked C emitted for a disposable library."""
    work = package.parent
    result = subprocess.run([compiler.resolve(), "emit-c", "--library-json", package], cwd=work,
                            stdout=subprocess.PIPE, env=env, check=True)
    source = work / (package.name + ".c")
    library = work / (package.name + ".so")
    source.write_text(json.loads(result.stdout)["source"])
    mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run(["cc", "-std=c11", "-O2", "-fPIC", mode, source.name, "-o", library.name],
                   cwd=work, check=True)
    return ct.CDLL(str(library))


def compare_readers(description, upstream, prepare_pair, run_cases, *, release=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("export", type=Path)
    parser.add_argument("--prior", type=Path, help=f"unmodified {upstream} package")
    parser.add_argument("--makotoc", type=Path, default=LIBRARIES.parent / "target/release/makotoc")
    if release:
        parser.add_argument("--kamotsu", type=Path, help="also verify and cold rebuild the isolated comparison library")
        parser.add_argument("--sanitize", action="store_true", help="include native, ASan and TSan tests on Apple ARM64")
    args = parser.parse_args()
    if release and args.sanitize and not args.kamotsu:
        parser.error("--sanitize requires --kamotsu")
    require(ct.sizeof(ct.c_size_t) == 8, "The exported wire ABI requires a 64-bit target")
    trial = args.export.resolve()
    name, _, tree = inventory(trial)
    if upstream == "iroha":
        require(name == "iroha", "Expected the client trial")
    else:
        require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-readers-") as tmp:
        work = Path(tmp).resolve()
        prior = args.prior
        if prior is None:
            pins = checkout.load_export_sources(LIBRARIES)
            checkout.export_package(LIBRARIES, work, upstream, pins[upstream], None)
            prior = work / upstream
        package = prepare_pair(trial, prior, work)
        env = isolated_env(work)
        run_cases(compile_library(args.makotoc, package, env))
        if release and args.kamotsu:
            tool = work / "kamotsu"
            shutil.copy2(args.kamotsu, tool)
            tool.chmod(0o555)
            release(tool, package, env, args.sanitize)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--prior", type=Path, help="unmodified iroha_data_model package")
    parser.add_argument("--makotoc", type=Path, default=LIBRARIES.parent / "target/release/makotoc")
    parser.add_argument("--kamotsu", type=Path,
                        help="also build, verify and cold rebuild this isolated library with Kamotsu")
    parser.add_argument("--sanitize", action="store_true",
                        help="include checked native, ASan and TSan tests on Apple ARM64 with --kamotsu")
    args = parser.parse_args()
    if args.sanitize and not args.kamotsu:
        parser.error("--sanitize requires --kamotsu")
    require(ct.sizeof(ct.c_size_t) == 8, "The exported wire ABI requires a 64-bit target")
    trial = args.export.resolve()
    name, _, tree = inventory(trial)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-wire-") as tmp:
        work = Path(tmp).resolve()
        pins = checkout.load_export_sources(LIBRARIES)
        prior = args.prior
        if prior is None:
            prior = work / "iroha_data_model"
            checkout.export_package(LIBRARIES, work, prior.name, pins[prior.name], None)
        package = prepare(trial, prior, work)
        env = isolated_env(work)
        run(compile_library(args.makotoc, package, env))
        if args.kamotsu:
            tool = work / "kamotsu"
            shutil.copy2(args.kamotsu, tool)
            tool.chmod(0o555)
            qualify_export(tool, package, env, goals=3009, cases=215, profile="makoto-linear/4",
                           capabilities=[], native=args.sanitize, sanitize=args.sanitize)
            reject_zero_weights(tool, package, env, "transaction::nonce_word#s30.bounds.1")


if __name__ == "__main__":
    main()
