"""Compare the linked Rust controls of the collected and vector trials.

The two timed images stay data. Check the whole ref_record body and its
eight cold slice_index_fail calls, including the source metadata and the
failure routine's message and formatting targets up to panic_fmt. The
benchmark driver separately pins the candidate text and Rust sources.
"""
from hashlib import sha256
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, driver, image_integrity as integrity, path_evidence
else:
    import arm
    import driver
    import image_integrity as integrity
    import path_evidence

require = arm.require
CALLS = tuple(range(1051, 1101, 7))
PAGES = tuple(i-6 for i in CALLS)
SHIFT = 0xf00
REFERENCES = {
    "chain": (integrity.PRIMARY, integrity.REPEAT, *integrity.REPLICAS),
    "slices": integrity.SLICES,
}


def _function(image, suffix, count):
    base, code = driver.unique(image, suffix)
    require(len(code) == 4*count and not any(base-8 < p < base+len(code) for p in image.patches),
            "unexpected Rust function extent or runtime patch")
    return base, struct.unpack(f"<{count}I", code)


def _call(base, words, index, target):
    w = words[index]
    require(w >> 26 == 0x25 and base+4*(index+arm.signed(w & 0x3ffffff, 26)) == target,
            "different Rust call destination")


def _pointer(base, words, index, reg):
    """ADRP Xd, page followed by an unshifted ADD Xd, Xd, #offset."""
    page, add = words[index:index+2]
    require(page & 0x9f00001f == 0x90000000 | reg and
            add & 0xffc003ff == 0x91000000 | (reg << 5) | reg, "different pointer calculation")
    imm = ((page >> 5) & 0x7ffff) * 4 + ((page >> 29) & 3)
    return ((base + 4*index) & ~4095) + 4096*arm.signed(imm, 21) + ((add >> 10) & 4095)


def _location(image, data, strings, p):
    require(data.backed and data.addr <= p and p+24 <= data.addr+data.size and p % 8 == 0,
            "Rust location outside constants")
    require(p in image.rebases and p not in image.bindings and
            p+8 not in image.patches and p+16 not in image.patches, "Rust location fixups")
    name, n, line, column = struct.unpack_from("<QQII", image.data, data.offset+p-data.addr)
    require(strings.addr <= name and name+n <= strings.addr+strings.size and
            image.read(name, n) == b"selfcheck.rs", "wrong Rust location file")
    return (p-data.addr, name-strings.addr, n, line, column)


def _inspect(image):
    start, words = _function(image, "_4main6corpus10ref_record", 1101)
    fail, cold = _function(image, "_4core5slice5index16slice_index_fail", 45)
    panic, _ = driver.unique(image, "_4core9panicking9panic_fmt")
    strings = image._section("__TEXT", "__cstring")
    data = image._section("__DATA_CONST", "__const")
    locations = []
    for page, call in zip(PAGES, CALLS, strict=True):
        _call(start, words, call, fail)
        locations.append(_location(image, data, strings, _pointer(start, words, page, 9)))

    # The same ADRP encoding may refer to a different page when its own
    # PC moves. Decode every pair, including unchanged instructions.
    formatter, messages = [], []
    for i, j, k in ((6, 12, 16), (22, 28, 32), (34, 40, 44)):
        _call(fail, cold, k, panic)
        target = _pointer(fail, cold, i, 8)
        formatter.append((target, image.function(target)))
        literal = _pointer(fail, cold, j, 0)
        require(strings.addr <= literal < strings.addr+strings.size, "message outside __cstring")
        messages.append(literal-strings.addr)
    return dict(start=start, words=words, fail=fail, cold=cold, panic=panic, locations=locations,
                formatter=formatter, messages=messages, data=data.addr, strings=strings.addr,
                literals=image.read(strings.addr, strings.size))


def _compare(before, after, kind):
    a, b = _inspect(before), _inspect(after)
    require(a["start"] == b["start"], "Rust loop moved")
    changes = [i for i in range(1101) if a["words"][i] != b["words"][i]]
    expected = sorted(CALLS + (PAGES if kind == "slices" else ()))
    require(changes == expected, "unexpected Rust loop difference")
    require(all(b[k]-a[k] == SHIFT for k in ("fail", "panic", "strings")) and
            b["data"]-a["data"] == (0x4000 if kind == "slices" else 0), "unexpected relocation")
    require(a["locations"] == b["locations"], "different Rust location metadata")
    require(a["literals"] == b["literals"] and a["messages"] == b["messages"],
            "different Rust panic text")
    require(a["formatter"] == b["formatter"], "different Rust number formatter")
    edits = [i for i in range(45) if a["cold"][i] != b["cold"][i]]
    require(edits == [6, 13, 22, 29, 34, 41], "unexpected slice failure instructions")

    def describe(image, info):
        return dict(image_sha256=sha256(image.data).hexdigest(),
                    rust_sha256=sha256(struct.pack("<1101I", *info["words"])).hexdigest(),
                    fail=info["fail"], panic=info["panic"], locations=info["data"], strings=info["strings"])

    return dict(kind=kind, words=1101, start=a["start"], changed=changes,
                failure_words=45, failure_changed=edits, calls=list(CALLS),
                source="selfcheck.rs", positions=[[l, c] for _, _, _, l, c in a["locations"]],
                before=describe(before, a), after=describe(after, b))


def audit(before: Path, after: Path, kind: str):
    """Compare two measure files. Only the admitted reference links may be the baseline."""
    require(kind in REFERENCES, "unknown timing driver")
    with TemporaryDirectory(prefix="rust-control-") as tmp:
        images = []
        for i, path in enumerate((before, after)):
            raw = path_evidence.read_regular(path, 0x100000, "timing driver")
            if not i:
                require(sha256(raw).hexdigest() in REFERENCES[kind], "wrong Rust baseline")
            snapshot = Path(tmp) / str(i)
            snapshot.write_bytes(raw)
            images.append(arm.Image(snapshot))
    result = _compare(*images, kind)
    for image in images:
        op, size, at, length = integrity.words(image.data, 2040, 4)
        require((op, size) == (29, 16) and at+length == len(image.data), "unexpected signature range")
        integrity.check_signature(image.data, at, executable_size=image.text.size)
    return result
