"""Compare all compact PeerId readers in generated C with the original implementations and a byte oracle."""
from collections import Counter
import ctypes as ct
import hashlib
import json
from pathlib import Path
from random import Random
import re
import shutil

if __package__:
    from .signature import encode
    from .wire_compare import Buffer, compare, compare_readers
else:
    from signature import encode
    from wire_compare import Buffer, compare, compare_readers
from libraries.studies.qualification import require

MANIFEST = """[package]
name = "peers"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["peer_id", "prior"]

[dependencies]
norito = { path = "../norito" }
"""

READERS = (("ed25519_key", 32), ("secp256k1_key", 33), ("bls_normal_key", 48))
ORIGINAL = "5f151ad176d9f3874d6190284e524263a3b349fcb8fe398ded77975c194ac08d"


def tests(path):
    body = Path(path).read_text()
    cases = re.findall(r"(?ms)^#\[test\]\nfn .*?^}", body)
    if len(cases) != 4 or len(cases) != body.count("#[test]"):
        raise ValueError(f"Expected all four PeerId tests in {path}")
    return cases


def restore(test):
    stripped = re.sub(r"^ +proof \{(?:[^{}]|\{[^{}]*\})*\}\n", "", test, flags=re.M)
    stripped = re.sub(r"^ +invariant (?!i <= 75$)[^\n]+\n", "", stripped, flags=re.M)
    # The original BLS initialization loop was written on one line.
    return stripped.replace("""    while i < data.len()
        decreases data.len() - i
    {
        data[i] = 1;
        i += 2;
    }""", "    while i < data.len() decreases data.len() - i { data[i] = 1; i += 2; }")


def check_tests(old, new):
    original = tests(old)
    current = tests(new)
    if [restore(case) for case in current] != original:
        raise ValueError("PeerId test changed beyond proof annotations")
    print("Restored all four original PeerId test bodies byte for byte")


def prepare(trial, prior, work):
    """Copy the entire revised module. Add only width contracts to the three original readers."""
    for name in ("norito", "sha2", "simdutf8"):
        shutil.copytree(trial / name, work / name, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    package = work / "peers"
    out = package / "src"
    out.mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(MANIFEST)
    for suffix in (".mkt", ".spec.mkt", ".proof.mkt"):
        path = trial / "iroha_model_base/src" / ("peer_id" + suffix)
        shutil.copyfile(path, out / path.name)
    raw = (prior / "src/peer_id.mkt").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ORIGINAL, "Review the original PeerId decoder")
    check_tests(prior / "src/peer_id.mkt", out / "peer_id.mkt")
    body = raw.decode().split("#[test]", 1)[0]
    body = body.replace("key: &mut [u8]) -> bool {", """key: &mut [u8]) -> bool
    ensures result ==> end == start + 11 + 2 * key.len() && end <= data.len()
{""")
    spec = ""
    for item, width in READERS:
        decl = f"pub fn {item}(data: &[u8], start: usize, end: usize) -> Option<[u8; {width}]>"
        require(body.count(decl) == 1, f"Review the prior {item} signature")
        spec += decl + f"""
    ensures match result {{
        Some(v) => end == start + {11 + 2 * width} && end <= data.len(),
        None => true,
    }};

example {item}([], 0, 0) == None;
example {item}([], 0, 0) != Some([0u8; {width}]);

"""
    (out / "prior.mkt").write_text(body.rstrip() + "\n")
    (out / "prior.spec.mkt").write_text(spec.rstrip() + "\n")
    return package


def cases(tag, width):
    # The compact key is a framed sequence of bytes with its tag in slot zero.
    key = bytes((2 + 157 * i) % 256 for i in range(width))
    original = encode(bytes([tag]) + key)
    prefix, suffix = b"\x34\x55\xfa", b"\x90\xfc"
    start = len(prefix)
    end = start + len(original)
    wire = prefix + original + suffix
    yield "boundary", original, 0, len(original), key
    yield "boundary", wire, start, end, key
    for pos in range(len(original)):
        yield "boundary", wire[:start + pos], start, start + pos, None
        yield "boundary", wire, start, start + pos, None
        yield "boundary", wire[:start + pos], start, end, None
    top = 2**64 - 1
    for lo, hi in ((0, 0), (end, start), (start, end + 1), (start + 1, end + 1),
                   (start - 1, end - 1), (start, top), (top, top), (top, 0),
                   (top - len(original), top), (top - len(original) + 1, 0)):
        yield "boundary", wire, lo, hi, None
    # A nonminimal compact field length is invalid even if its value is right.
    long_form = bytes([original[0] | 128, 0]) + original[1:]
    yield "boundary", long_form, 0, len(long_form), None

    # Cross every small width and the first multi-byte lengths with several tags.
    for size in (*range(65), 127, 128, 255, 256):
        payload = bytes([2]) * size
        for algorithm in (0, 1, 2, 3, 255):
            field = encode(bytes([algorithm]) + payload)
            expected = payload if (size, algorithm) == (width, tag) else None
            yield "width_tag", field, 0, len(field), expected

    # Change every byte to every other value. Only the raw key bytes can vary.
    for pos, byte in enumerate(original):
        for replacement in range(256):
            if replacement == byte:
                continue
            changed = bytearray(wire)
            changed[start + pos] = replacement
            expected = None
            if pos >= 12 and pos % 2 == 0:
                candidate = bytearray(key)
                candidate[(pos - 12) // 2] = replacement
                if tag != 1 or candidate[0] in (2, 3):
                    expected = bytes(candidate)
            yield "substitution", bytes(changed), start, end, expected

    rng = Random(103094 + tag)
    for i in range(1024):
        sample = rng.randbytes(width)
        if tag == 1:
            sample = bytes([2 + i % 2]) + sample[1:]
        field = encode(bytes([tag]) + sample)
        offset = i % 37
        wire = rng.randbytes(offset) + field + rng.randbytes(i % 31)
        yield "random", wire, offset, offset + len(field), sample
        invalid = bytearray(rng.randbytes(len(wire)))
        invalid[offset] = 0
        yield "random", bytes(invalid), offset, offset + len(field), None


def readers(lib, item, width):
    class OptionKey(ct.Structure):
        _fields_ = [("tag", ct.c_uint8), ("value", ct.c_uint8 * width)]

    functions = {}
    for module in ("peer_id", "prior"):
        fn = getattr(lib, f"makoto_5peers_{len(module)}{module}_{item}")
        fn.argtypes = [ct.POINTER(Buffer), ct.c_uint64, ct.c_uint64]
        fn.restype = OptionKey
        functions[module] = fn
    return functions


def run(lib):
    total = Counter()
    for tag, (item, width) in enumerate(READERS):
        functions = readers(lib, item, width)
        counts = Counter()
        for i, (kind, wire, start, end, expected) in enumerate(cases(tag, width)):
            compare(functions, f"{item} {kind} case {i}", wire, expected, start, end)
            counts[kind + ("_rejected" if expected is None else "_accepted")] += 1
        accepted = width * 255 - (254 if tag == 1 else 0)
        size = 11 + 2 * width
        require(counts == {"boundary_accepted": 2, "boundary_rejected": 3 * size + 11,
                           "width_tag_accepted": 1, "width_tag_rejected": 344,
                           "substitution_accepted": accepted, "substitution_rejected": size * 255 - accepted,
                           "random_accepted": 1024, "random_rejected": 1024},
                f"Unexpected coverage for {item}: {counts}")
        print(item, json.dumps(counts, sort_keys=True))
        total.update(counts)
    print(f"Both PeerId reader implementations matched all {sum(total.values())} cases")


if __name__ == "__main__":
    compare_readers(__doc__, "iroha_model_base", prepare, run)
