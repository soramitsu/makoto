"""Cross-check generated compact block readers with the original code and independent oracles."""
import ctypes as ct
import hashlib
import shutil

if __package__:
    from .wire_compare import Buffer, MANIFEST, compact, compare_readers
else:
    from wire_compare import Buffer, MANIFEST, compact, compare_readers
from libraries.studies.qualification import require


MODULES = {
    "block_header": ("confidential", "a76c401560306cc0092295ad6e0b451e128ed41a4edfc15d45ae2f4217030ac0"),
    "block_wire": ("option_matches", "0c2435c2b60c980836b3caa57b186974bd10275480771062862f0d8cf77d1320"),
}


def function(root, module, item):
    text = (root / (module + ".mkt")).read_text()
    start = "fn " + item + "("
    require(text.count(start) == 1, "Expected a single definition of " + item)
    pos = text.index(start)
    return text[pos:text.index("\n}\n", pos) + 3]


def prepare(trial, prior, work):
    for name in ("norito", "sha2", "simdutf8"):
        shutil.copytree(trial / name, work / name, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    current = trial / "iroha_data_model/src"
    package = work / "wire"
    out = package / "src"
    out.mkdir(parents=True)
    modules = '["block_header", "block_wire", "block_entries"]'
    (package / "Kamotsu.toml").write_text(MANIFEST.replace('["signed_payload", "transaction"]', modules))
    for module, (item, digest) in MODULES.items():
        old = function(prior / "src", module, item)
        require(hashlib.sha256(old.encode()).hexdigest() == digest, f"Review the original {item}")
        if module == "block_header":
            sig = "(data: &[u8], start: usize, end: usize) -> bool"
            args = "(&data, start, end)"
            tiny = "([], 0, 0)"
            clause = "data.len() == 0 ==> !result"
            # The original loop needs one proof-only invariant for the exported
            # empty-input contract. Its executable statements remain unchanged.
            old = old.replace("invariant i <= 5", "invariant i <= 5\n        invariant i == 0 || data.len() > 0")
        else:
            sig = "(prefix: &[u8; 11], length: usize) -> bool"
            args = "(&prefix, length)"
            tiny = "([0u8; 11], 0)"
            clause = "length == 0 ==> !result"
        require(old.startswith("fn " + item + sig + " {"), "Review the original reader")
        old = old.replace("fn " + item + sig + " {", "fn original" + sig + "\n    ensures " + clause + "\n{")
        body = "use payload::Layout;\n\n" + old + "\n" + function(current, module, item)
        spec = ""
        for name, call in (("current", item), ("prior", "original")):
            decl = "pub fn " + name + sig
            body += f"\n{decl} {{\n    {call}{args}\n}}\n"
            spec += f"{decl}\n    ensures {clause};\n"
            spec += f"example {name}{tiny} == false;\nexample {name}{tiny} != true;\n\n"
        (out / (module + ".mkt")).write_text(body)
        (out / (module + ".spec.mkt")).write_text(spec.rstrip() + "\n")
    # The count test uses a Python oracle for the original shift and OR.
    # Require the operation it models and the new helper call to remain in place.
    prior_count = function(prior / "src", "block_entries", "consume")
    require("e.count |= (byte as u64) << ((e.used * 8) as u32);" in prior_count.replace("<<%", "<<"),
            "Review the original count operation")
    require("e.count = count_digit(e.count, e.used, byte);" in function(current, "block_entries", "consume"),
            "Review the count helper call")
    digit = function(current, "block_entries", "count_digit")
    sig = "pub fn current(count: u64, index: usize, byte: u8) -> u64"
    (out / "block_entries.mkt").write_text(digit + "\n" + sig + " {\n    count_digit(count, index, byte)\n}\n")
    (out / "block_entries.spec.mkt").write_text(sig + """
    requires index < 8
    ensures byte == 0 ==> result == count;
example current(10, 7, 0) == 10;
example current(10, 7, 0) != 0;
""")
    return package


def option_cases():
    # The stored prefix covers the tag and up to ten length bytes.
    # For short lengths, enumerate every pair of the first two digits.
    for a in range(256):
        for b in range(256):
            prefix = bytes([1, a, b]) + bytes(8)
            n = a if a < 128 else a % 128 + (b % 128) * 128
            good = len(compact(n)) + 1 + n
            canonical = prefix.startswith(b"\x01" + compact(n))
            for length in sorted({0, 1, 2, good - 1, good, good + 1}):
                yield prefix, length, canonical and length == good
    for tag in range(256):
        for length in range(4):
            yield bytes([tag]) + bytes(10), length, (tag, length) in ((0, 1), (1, 2))
    # Include every transition to a wider encoding, the maximum in-bounds
    # length and overflows both of the length word and of the enclosing span.
    maximum = (1 << 64) - 1
    transitions = [(1 << (7 * i)) + delta for i in range(1, 10) for delta in (-1, 0)]
    for n in transitions + [maximum - 11, maximum - 10, maximum, maximum + 1]:
        encoded = compact(n)
        prefix = (b"\x01" + encoded).ljust(11, b"\xfe")
        good = len(encoded) + 1 + n
        for length in (len(encoded), good - 1, good, good + 1, maximum, good & maximum):
            if length <= maximum:
                yield prefix, length, good == length


def digest_cases():
    absent = b"\x01\x00"
    digest = absent * 5
    for i in range(len(digest)):
        for byte in range(256):
            changed = digest[:i] + bytes([byte]) + digest[i + 1:]
            yield b"\x7e" + changed + b"\x72", 1, 11, byte == digest[i]
    array = b"\x42\x01\x40" + b"\x01\xff" * 32
    word = b"\x06\x01\x04" + bytes(4)
    for mask in range(32):
        fields = [array, word, word, word, array]
        raw = b"".join(part if mask & (1 << i) else absent for i, part in enumerate(fields))
        yield raw, 0, len(raw), True
        wire = b"\xff" + raw + b"\xff"
        for end in range(len(wire) + 2):
            yield wire, 1, end, end == len(raw) + 1
    yield b"", 0, 0, False
    yield digest, (1 << 64) - 1, len(digest), False
    yield digest, 0, (1 << 64) - 1, False


def run(lib):
    prefix_type = ct.c_uint8 * 11
    matches = {}
    confidential = {}
    for name in ("prior", "current"):
        fn = getattr(lib, f"makoto_4wire_10block_wire_{name}")
        fn.argtypes = [ct.POINTER(prefix_type), ct.c_uint64]
        fn.restype = ct.c_uint8
        matches[name] = fn
        fn = getattr(lib, f"makoto_4wire_12block_header_{name}")
        fn.argtypes = [ct.POINTER(Buffer), ct.c_uint64, ct.c_uint64]
        fn.restype = ct.c_uint8
        confidential[name] = fn
    digit = lib.makoto_4wire_13block_entries_current
    digit.argtypes = [ct.c_uint64, ct.c_uint64, ct.c_uint8]
    digit.restype = ct.c_uint64
    digits = 0
    for count in (0, 1, (1 << 64) - 1, 0x123456789abcdef0):
        for index in range(8):
            for byte in range(256):
                expected = count | (byte << (index * 8))
                require(digit(count, index, byte) == expected, f"Count mismatch {count} {index} {byte}")
                digits += 1
    require(digits == 8192, "Review digit cases")
    print(f"Count digit matched the original little-endian operation in {digits} cases", flush=True)
    options = [0, 0]
    for prefix, length, expected in option_cases():
        arg = prefix_type.from_buffer_copy(prefix)
        for name, fn in matches.items():
            if fn(ct.byref(arg), length) != expected or bytes(arg) != prefix:
                raise ValueError(f"{name} option mismatch {prefix.hex()} {length}, expected {expected}")
        options[expected] += 1
    require(options == [344524, 49065], f"Review option cases {options}")
    print(f"Both option readers matched {options[1]} valid and {options[0]} invalid spans", flush=True)
    headers = [0, 0]
    for wire, start, end, expected in digest_cases():
        array = (ct.c_uint8 * len(wire)).from_buffer_copy(wire)
        buf = Buffer(array, len(wire))
        view = bytes(buf)
        for name, fn in confidential.items():
            result = fn(ct.byref(buf), start, end)
            if result != expected or bytes(buf) != view or bytes(array) != wire:
                raise ValueError(f"{name} digest mismatch {wire.hex()} [{start},{end}), expected {expected}")
        headers[expected] += 1
    require(headers == [5289, 74], f"Review digest cases {headers}")
    print(f"Both digest readers matched {headers[1]} valid and {headers[0]} invalid spans", flush=True)


if __name__ == "__main__":
    compare_readers(__doc__, "iroha_data_model", prepare, run)
