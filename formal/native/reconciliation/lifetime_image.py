#!/usr/bin/env python3
"""Bind the local Lean destructor and stub to a bounded Apple ARM64 relink.

The image is read as data. Check the four incoming calls, release sites
and lazy binding through the external loader boundary. A valid binding
does not prescribe runtime symbol resolution or the behavior of free.
"""
import argparse
from copy import copy
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import boundary_image, boundary_storage as storage
else:
    import boundary_image
    import boundary_storage as storage

code, require = storage.code, storage.require
BASE, SUFFIX, _ = storage.FUNCTIONS["drop"]
STUB, SLOT = storage.IMPORTS["_free"]
SYMBOL = "__RINvNtCsgtPOCBgevO_4core3ptr9drop_glueNtNtNt" + SUFFIX
BODY = "cfb5affa7d4073eea48e3523708da82bfc51a403be337a103a43251de27951bf"
TRAMPOLINE = "43900a13a561b0a0ca9a705e224259f1abe3031d281fe2503a3d4a4068352e9d"
FAILURE = "837c2d363b59d56ed98c5ab60ed819f21b63fbbc23a0b1db932f953a1c3b81f0"


def _lean(source, name, words, *, controls_for=None):
    """Check a literal list without elaborating or executing the Lean source."""
    mode = "literal-controls" if controls_for else "literal"
    request = json.dumps([controls_for or "", name, words], separators=(",", ":")).encode("ascii")
    data = boundary_image.arm.run_checker("reconciliation/acquire_words", [mode],
                                         [source.encode("utf-8"), request])
    if controls_for:
        return json.loads(data)


def _clean(image, start, size):
    require(not any(start - 8 < p < start + size for p in image.patches), "runtime text fixup")
    seg = image._segment_named("__TEXT")
    filepos = seg[3] + start - seg[1]
    require(not any(a < filepos + size and filepos < b for a, b in image.data_in_code),
            "data in release code")


def _failure(image):
    """Bind the eleven words from the error payload store to the common RET."""
    scratch, suffix, _ = storage.FUNCTIONS["scratch"]
    base, body = code._code(image, suffix)
    start, words = base + 4*149, body[149:160]
    require(base == scratch and start == 0x1000074ac, "wrong scratch error entry")
    digest = sha256(boundary_image._packed(words)).hexdigest()
    require(digest == FAILURE, "changed scratch error words")
    source = Path(__file__).with_name("LifetimeFailureImage.lean").read_text()
    _lean(source, "words", words)

    setup = body[:6]
    _lean(Path(__file__).with_name("LifetimeFailureFrame.lean").read_text(), "prologue", setup)

    def entry(candidate):
        r = code._Reader(base, candidate)
        r.need(0xd10003ff | (288 << 10))
        for i, (a, b) in enumerate(((28, 27), (22, 21), (20, 19), (29, 30))):
            r.need(code._pair(a, b, 31, 224 + 16*i))
        r.need(code._add(29, 31, 272))
        r.done()

    def read(candidate):
        r = code._Reader(start, candidate)
        r.need(0x3c800000 | (8 << 12), 0x92800000 | 8, code._memory(8, 0, 0, load=False),
               code._add(0, 31, 8))
        r.jump(BASE)
        for i, (a, b) in enumerate(((29, 30), (20, 19), (22, 21), (28, 27))):
            r.need(code._pair(a, b, 31, 272 - 16*i, load=True))
        r.need(code._add(31, 31, 288), 0xd65f03c0)
        r.done()

    section = {"entry": start, "index": 149, "words": words, "sha256": digest, "prologue": setup}
    return section, code._changes(words, read), code._changes(setup, entry)


def _sites(image):
    """Include the reservation failure path and both unwind landing pads."""
    sites, edits = [], 0
    scratch, suffix, _ = storage.FUNCTIONS["scratch"]
    for name, base, symbol, indices, off in (
        ("bounded", boundary_image.BASE, boundary_image.SUFFIX, [219, 282, 287], 224),
        ("scratch", scratch, suffix, [153], 8),
    ):
        start, words = code._code(image, symbol)
        require(start == base, "wrong incoming function " + name)
        found = [i for i, w in enumerate(words)
                 if w >> 26 == 0x25 and base + 4*(i + boundary_image.arm.signed(w & 0x3ffffff, 26)) == BASE]
        require(found == indices, "changed release sites " + name)
        for i in found:
            pc = base + 4*i

            def read(candidate):
                r = code._Reader(pc - 4, candidate)
                r.need(code._add(0, 31, off))
                r.jump(BASE)
                r.done()

            if name == "scratch":
                # These two words are already mutated as part of _failure.
                read(words[i-1:i+1])
            else:
                edits += code._changes(words[i-1:i+1], read)
            sites.append({"function": name, "index": i, "pc": pc, "link": pc+4, "header_offset": off,
                          "words": words[i-1:i+1]})
    return sites, edits


def _blocks(words):
    r = code._Reader(BASE, words)
    frees = storage._drop(r, {"_free": STUB})["frees"]
    r.done()
    blocks = []
    for c, site in enumerate(frees):
        i = 4+4*c
        skip = i+1 + boundary_image.arm.signed((words[i+1] >> 5) & 0x7ffff, 19)
        blocks.append({"capacity": (words[i] >> 10 & 4095)*8, "pointer": (words[i+2] >> 10 & 4095)*8,
                       "skip": skip, "site": site, "tail": words[site] >> 26 == 5})
    return blocks


def _binding(image, table):
    binder, binder_bits = storage._binder(image)
    entry, stub_bits = storage._import(image, "_free", STUB, SLOT, table, binder["start"])
    for a, n in ((STUB, 12), (entry["helper"], 12), (binder["start"], 24)):
        _clean(image, a, n)
    return entry, binder, {"free": stub_bits, "binder": binder_bits}


def _execution(record, mode):
    data = json.dumps(record, separators=(",", ":"), allow_nan=False).encode("ascii")
    return json.loads(boundary_image.arm.run_checker("reconciliation/lifetime_words", [mode], [data]))


def check(path):
    image = boundary_image.arm.Image(path)
    start, words = code._code(image, SUFFIX)
    require(start == BASE and image.function(start)[0] == SYMBOL, "wrong Columns destructor")
    body = sha256(boundary_image._packed(words)).hexdigest()
    require(body == BODY, "changed destructor bytes")
    failure, failure_bits, prologue_bits = _failure(image)
    sites, count = _sites(image)
    entry, binder, bits = _binding(image, storage._lazy_bindings(image))
    trampoline = sha256(boundary_image._packed(entry["words"])).hexdigest()
    require(trampoline == TRAMPOLINE, "changed free stub")
    source = Path(__file__).with_name("LifetimeImage.lean").read_text()
    _lean(source, "words", words)
    _lean(source, "stubWords", entry["words"])
    bits.update(destructor=code._changes(words, _blocks), incoming=count,
                failure=failure_bits, prologue=prologue_bits)
    record = {"entry": BASE, "symbol": SYMBOL, "words": words, "sha256": body, "sites": sites,
              "blocks": _blocks(words), "free": {**entry, "sha256": trampoline, "symbol": "_free"},
              "failure": failure, "binder": binder, "rejected_bits": bits}
    record["execution"] = _execution(record, "summary")
    return record


def controls(path):
    """Check source pairing and import metadata separately from instruction changes."""
    record = check(path)
    image = boundary_image.arm.Image(path)
    entry = record["free"]
    table = storage._lazy_bindings(image)
    labels = []

    def reject(label, op, reason):
        try:
            op()
        except ValueError as err:
            require(reason in str(err), "unexpected failure for " + label + ": " + str(err))
            labels.append(label)
        else:
            raise ValueError("accepted " + label)

    for module, name, words in (("LifetimeImage", "words", record["words"]),
                                ("LifetimeImage", "stubWords", entry["words"]),
                                ("LifetimeFailureImage", "words", record["failure"]["words"]),
                                ("LifetimeFailureFrame", "prologue", record["failure"]["prologue"])):
        source = Path(__file__).with_name(module + ".lean").read_text()
        labels.extend(_lean(source, name, words, controls_for=module))

    for attr in ("patches", "bindings", "rebases"):
        bad = copy(image)
        setattr(bad, attr, getattr(image, attr) - {SLOT})
        reject("remove free " + attr, lambda: _binding(bad, table), "wrong storage import")
    for label, row in (("symbol", ("_malloc", 1, 0)), ("ordinal", ("_free", 2, 0)),
                       ("addend", ("_free", 1, 4))):
        bad = copy(image)
        bad.bind_names = {**image.bind_names, SLOT: row}
        reject("wrong free " + label, lambda: _binding(bad, table), "wrong storage import")
    for loc in (STUB, entry["helper"], record["binder"]["start"]):
        bad = copy(image)
        bad.patches = image.patches | {loc-1}
        reject(f"overlapping fixup {loc:#x}", lambda: _binding(bad, table), "runtime text fixup")
        bad = copy(image)
        seg = image._segment_named("__TEXT")
        off = seg[3] + loc - seg[1]
        bad.data_in_code = image.data_in_code + [(off, off+4)]
        reject(f"data in code {loc:#x}", lambda: _binding(bad, table), "data in release code")
    bad = copy(image)
    data = bytearray(image.data)
    pointers = image._section("__DATA", "__la_symbol_ptr")
    data[pointers.offset + SLOT - pointers.addr] ^= 4
    bad.data = bytes(data)
    reject("wrong initial helper", lambda: _binding(bad, table), "wrong initial lazy pointer")
    entries = bytearray(table)
    entries[entry["binding_offset"]] ^= 1
    reject("wrong binding bytes", lambda: _binding(image, entries), "wrong lazy binding")
    return labels + _execution(record, "controls")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image", type=Path, required=True)
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    report = check(args.image)
    if args.controls:
        report["controls"] = controls(args.image)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))
