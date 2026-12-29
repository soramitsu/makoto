#!/usr/bin/env python3
"""Cross-check the pinned Sail register graph against Darwin ARM64 code.

Derive static roots from generated declarations and common symbols. Use
the model object's relocation records to identify reference sites, and
decode the linked instructions with the model_storage checker. No model
execution, debugging information or disassembler is needed for replay.

This checks named static storage and direct references only. A vector or
GMP object owns a header here. Its dynamic storage, other memory accesses
through pointers, bounds, control flow and runtime behavior remain outside
the check. The source graph can retain uncompiled edges by construction.
"""
import argparse
from collections import Counter
import gzip
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import Struct, iter_unpack, pack, unpack_from
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple

if __package__:
    from .path_evidence import check, read_regular
else:
    from path_evidence import check, read_regular

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

MODEL = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
SNAPSHOT = "44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e"
OBJECT = "3ce897f413404b580ddac980f4cca91d20a02844a4e4c1e732bcde0dccd21f1f"
LINKS = {
    "c512bcd8766c194d4cb828b20c9029cb9a647e6d21fcf32a2d91965521f45585": "original",
    "1a1c0a6d12bc958f1b8014ac922297e79d4eb0820c1a386e22251022855479b6": "rebuilt",
}
# The same graph exported by vector_continuous (support.json) and
# vector_hidden (registers.json, with the two extra Lean module digests).
SUPPORT = ("f3fc9afeda5cbc0897ac78497f9b8702176e6a2ac3d35f012a3eafda55e1fe28",
           "bcdc90b7a8af628fda4df37289230a87bf661ac6663e402c31987c8aefc161fd")
GRAPH = "d284d8555fa3f94a913ad3f7d5231ee551acfa3ebd00c392b93fa8a53b92a3dd"


def pinned(path, limit, digests, label):
    data = read_regular(path, limit, "invalid "+label)
    digest = sha256(data).hexdigest()
    check(digest in digests, "wrong "+label)
    return data, digest


CHECKER = "reconciliation/model_storage"
TARGET = Struct("<QQQIIII")


@lru_cache(maxsize=2048)
def _layout(fields):
    payload = b"".join(pack("<QQ", width, alignment) for width, alignment in fields)
    return tuple(json.loads(run_checker(CHECKER, ["layout"], [payload])))


def record(fields):
    return _layout(tuple(fields))


def declarations(src, registers):
    """Restricted Darwin LP64 layout for exactly the generated register types.

    Assume 4-byte enums and the pinned runtime ABI for sail_int and lbits.
    The comparison with n_value and n_desc below checks both quantities.
    """
    bodies = {}
    for match in re.finditer(rb"struct (\w+) \{", src):
        start = match.end()
        stop = src.index(b"\n};" if src[start] == 10 else b"};", start)
        bodies[match[1]] = src[start:stop].strip()

    def layout(name):
        if name in (b"bool", b"uint64_t", b"sail_int", b"lbits"):
            return {b"bool": (1, 1), b"uint64_t": (8, 8), b"sail_int": (16, 8), b"lbits": (16, 8)}[name]
        if name.startswith(b"enum "):
            return 4, 4
        if name.startswith(b"zz5vec"):
            check(re.fullmatch(rb"size_t len;\n  (?:struct |enum )?\w+ \*data;", bodies[name]),
                  "unknown vector representation")
            return record([(8, 8), (8, 8)])
        check(name.startswith(b"struct "), "unknown register type")
        body = bodies[name[7:]]
        if name.startswith(b"struct zoption"):
            # Both payloads dominate the empty constructor's unit field.
            option = re.fullmatch(rb"enum kind_\w+ kind;\s+union \{\s+"
                                  rb"struct \{ unit zNone\w+; \};\s+"
                                  rb"struct \{ (enum zInterruptID|lbits) zSome\w+; \};\s+\};", body)
            check(option, "unknown option representation")
            return record([(4, 4), layout(option[1])])
        fields = []
        for line in body.splitlines():
            field = re.fullmatch(rb"(\w+) z\w+;", line.strip())
            check(field, "unknown struct field")
            fields.append(layout(field[1]))
        return record(fields)

    rows = re.findall(rb"// register (\w+)\n((?:struct |enum )?\w+) (z\w+);", src)
    check(sorted(name.decode() for name, _, _ in rows) == registers and
          len(rows) == src.count(b"// register ") == 1391, "changed register inventory")
    result = {}
    for name, kind, symbol in rows:
        check(symbol == b"z"+name.replace(b"z", b"zz"), "wrong C register name")
        result["_"+symbol.decode()] = layout(kind)
    check(len(result) == len(rows), "repeated C symbol")
    return result


class Section(NamedTuple):
    name: bytes
    segment: bytes
    address: int
    size: int
    offset: int
    alignment: int
    relocations: int
    count: int
    flags: int
    first: int
    stride: int


class Mach:
    """Read LC_SEGMENT_64 and LC_SYMTAB in pinned thin little-endian images."""
    def __init__(self, data, kind):
        magic, cpu, sub, filetype, n, size, _, _ = unpack_from("<8I", data)
        check((magic, cpu, sub, filetype) == (0xFEEDFACF, 0x0100000C, 0, kind),
              "wrong Mach-O header")
        self.data = memoryview(data)
        self.sections = [None]  # n_sect is one based
        self.symbols = []
        self.indirect = ()
        p = 32
        for _ in range(n):
            cmd, length = unpack_from("<II", data, p)
            check(8 <= length <= 32+size-p, "bad load command size")
            if cmd == 0x19:
                count, = unpack_from("<I", data, p+64)
                check(length == 72+80*count, "bad segment size")
                for i in range(count):
                    name, segment, *fields = unpack_from("<16s16sQQ8I", data, p+72+80*i)
                    self.sections.append(Section(name.rstrip(b"\0"), segment.rstrip(b"\0"), *fields[:9]))
            elif cmd == 11 and kind == 2:
                offset, count = unpack_from("<II", data, p+56)
                self.indirect = unpack_from(f"<{count}I", data, offset)
            elif cmd == 2:
                check(not self.symbols and length == 24, "bad symbol command")
                start, count, strings, length_names = unpack_from("<4I", data, p+8)
                table = data[strings:strings+length_names]
                entries = self.data[start:start+16*count]
                check(len(entries) == 16*count and len(table) == length_names, "truncated symbol table")
                for s, typ, section, desc, address in iter_unpack("<IBBHQ", entries):
                    name = table[s:table.index(b"\0", s)].decode()
                    self.symbols.append((name, typ, section, desc, address))
            p += length
        check(p == 32+size and self.symbols and self.sections[1].name == b"__text",
              "incomplete Mach-O layout")

    def content(self, section):
        start, n = section.offset, section.size
        check(start and start+n <= len(self.data), "truncated section")
        return self.data[start:start+n]

    def relocations(self, section):
        start = section.relocations
        stop = start+8*section.count
        check(start and stop <= len(self.data), "truncated relocations")
        return iter_unpack("<II", self.data[start:stop])

    def imports(self, name, section_type, stride=0):
        section, = (s for s in self.sections[1:] if s.name == name)
        check(section.flags & 255 == section_type and section.stride == stride, "wrong import layout")
        width = stride or 8
        check(section.size % width == 0, "truncated imports")
        return {self.symbols[self.indirect[section.first+i]][0]: section.address+i*width
                for i in range(section.size//width)}


def function_ranges(obj):
    """Require an exact tiling of __text by unwind records and named functions."""
    section = obj.sections[7]
    check(section.name == b"__compact_unwind" and section.size == 32*section.count,
          "missing unwind records")
    labels = {a: name for name, _, s, _, a in obj.symbols if s == 1 and name != "ltmp0"}
    check(len(labels) == section.count == 39_617, "missing function labels")
    starts, end = [], 0
    for pc, size, _, personality, lsda in iter_unpack("<QIIQQ", obj.content(section)):
        check(pc == end and pc in labels and size and size % 4 == 0 and not (personality or lsda),
              "misaligned or overlapping unwind records")
        starts.append(pc)
        end += size
    check(end == obj.sections[1].size, "uncovered code")
    for i, (address, info) in enumerate(obj.relocations(section)):
        check(address == 32*(section.count-1-i) and info == 0x06000001, "wrong unwind relocation")
    return starts, labels



def common_layout(obj, layouts):
    """Match every C type against ARM64 Mach-O common size and alignment."""
    symbols = {name: (size, 1 << (desc >> 8)) for name, typ, section, desc, size in obj.symbols
               if (typ, section) == (1, 0) and size}
    check(len(symbols) == 265_916, "incomplete common symbols")
    for symbol, layout in layouts.items():
        check(symbols.get(symbol) == layout, "wrong register size or alignment "+symbol)
    return symbols


def disjoint(symbols, addresses, base, size):
    missing = len(symbols.keys() - addresses.keys())
    data = bytearray(pack("<QQQQ", base, size, len(symbols), missing))
    if not missing:
        for address, name in sorted((addresses[n], n) for n in symbols):
            key = name.encode("utf-8", "surrogateescape")
            data.extend(pack("<QQQQ", address, *symbols[name], len(key)))
            data.extend(key)
        for name in addresses.keys() - symbols.keys():
            data.extend(pack("<Q", addresses[name]))
    run_checker(CHECKER, ["ranges"], [data])


def linked_image(link, sizes, labels, starts, text_size):
    addresses = {}
    common = {}
    for name, typ, section, desc, addr in link.symbols:
        if section == 10:
            check((typ, desc) == (15, 0) and name not in common, "ambiguous common symbol")
            common[name] = addr
        elif section == 1:
            # Some local OUTLINED_FUNCTION labels in the adapter repeat.
            addresses[name] = None if name in addresses else addr
    data = link.sections[10]
    check((data.segment, data.name, data.flags) == (b"__DATA", b"__common", 1),
          "expected zero-filled common storage")
    disjoint(sizes, common, data.address, data.size)
    check(not addresses.keys() & common.keys(), "text/data symbol collision")
    text = link.sections[1]
    # The rebuilt link folds identical functions. Re-index the linked
    # instructions by object offset. Each folded body must satisfy all
    # aliases' relocations and all their unrelocated instruction words.
    body = link.content(text)
    intervals = {}
    code = memoryview(bytearray(text_size))
    for start, end in zip(starts, starts[1:]+[text_size]):
        pc = addresses.get(labels[start])
        size = end-start
        check(pc and pc % 4 == 0 and text.address <= pc and pc+size <= text.address+text.size,
              "missing or truncated linked function")
        check(intervals.setdefault(pc, size) == size, "different sizes for folded functions")
        offset = pc-text.address
        code[start:end] = body[offset:offset+size]
    previous = min(intervals)
    for pc, size in sorted(intervals.items()):
        check(pc == previous, "gap or partial overlap in linked model text")
        previous += size
    return common, addresses, code, len(intervals)


def graph_coverage(report, uses, calls):
    graph = report["graph"]
    source = encoded([graph["ordinary"], graph["gated"], graph["refs"],
                      report["support"], report["support_all"]])

    def project(edges):
        return b"".join(pack("<HH", *edge) for edge in edges)

    return json.loads(run_checker(CHECKER, ["graph"], [source, project(uses), project(calls)]))


def branch_target(pc, word):
    data = TARGET.pack(0, pc, 0, 0, 0, word, 0)
    return int(run_checker(CHECKER, ["target"], [data]))


def address_target(pc, obj_page, obj_load, page, offset, indirect):
    data = TARGET.pack(1+int(indirect), pc, 0, obj_page, obj_load, page, offset)
    return int(run_checker(CHECKER, ["target"], [data]))


def relocation_check(obj, link, labels, starts, common, addresses, code, report):
    """Classify every __text relocation, resolving calls and GOT pairs.

    Other PAGE21/PAGEOFF relocations address local constants or named C
    exception globals. They have no target in the register/function graph.
    """
    check(sys.byteorder == "little", "little-endian host required")
    section = obj.sections[1]
    raw = obj.content(section).cast("I")
    actual = code.cast("I")
    patched = memoryview(bytearray(raw)).cast("I")
    stubs, got = link.imports(b"__stubs", 8, 12), link.imports(b"__got", 6)
    names = {"_"+n: v for n, v in report["graph"]["functions"].items()}
    regs = {"_z"+n.replace("z", "zz"): i for i, n in enumerate(report["registers"])}
    generated = {n for n in labels.values() if n in names}
    check(len(generated) == 14_625 and len(names) == 14_632, "changed generated functions")
    uses, calls, raw_registers = set(), set(), set()
    lifetime, callers = Counter(), Counter()
    static = imported = register_pairs = branches = generated_calls = 0
    prev, pending = len(code), None
    j = len(starts)-1
    start, end = starts[j], len(code)
    caller = labels[start]
    bias = addresses[caller]-start
    stack_calls = set()
    targets = bytearray()

    def flush():
        if targets:
            run_checker(CHECKER, ["targets"], [targets])
            targets.clear()

    def add(kind, at, target, original, load, page, offset):
        if target is None:
            flush()
            raise ValueError(("wrong linked branch target", "wrong linked static address",
                              "wrong linked GOT address")[kind])
        targets.extend(TARGET.pack(kind, at, target, original, load, page, offset))
        if len(targets) >= 32768 * TARGET.size:
            flush()

    # Complete relocation tag byte including pcrel, length and external bits.
    for pc, info in obj.relocations(section):
        tag = info >> 24
        symbol = info & 0xffffff
        name, typ, seg, _, size = obj.symbols[symbol]
        check(pc < prev and pc % 4 == 0, "unordered text relocations")
        if pending is not None:
            check((pc, info) == pending, "unpaired GOT address relocation")
            pending = None
        else:
            check(tag != 0x5d, "missing GOT offset relocation")
        prev = pc
        while pc < start:
            j -= 1
            start, end = starts[j], start
            caller = labels[start]
            bias = addresses[caller]-start
        i = pc//4
        patched[i] = actual[i]
        if tag == 0x2d:  # ARM64_RELOC_BRANCH26
            check((seg == 1 or (typ, seg, size) == (1, 0, 0)) and raw[i] == 0x94000000,
                  "unexpected call target or branch addend")
            target = addresses.get(name) if seg == 1 or name in addresses else stubs.get(name)
            add(0, bias+pc, target, raw[i], 0, actual[i], 0)
            branches += 1
            if name in names:
                if caller in names:
                    calls.add((names[caller], names[name]))
                    generated_calls += 1
                else:
                    callers[caller] += 1
        elif tag == 0x6c:  # ARM64_RELOC_GOT_LOAD_PAGEOFF12
            pending = pc-4, (0x5d << 24) | symbol
        elif tag == 0x5d:  # ARM64_RELOC_GOT_LOAD_PAGE21
            check((typ, seg) == (1, 0), "unexpected GOT symbol")
            check(pc+4 < end, "pair spans functions")
            target = common.get(name) if size else got.get(name)
            add(1 if size else 2, bias+pc, target, raw[i], raw[i+1], actual[i], actual[i+1])
            if size:
                static += 1
            else:
                imported += 1
                if name == "___chkstk_darwin":
                    check(raw[i] & 31 == 16 and actual[i+2] == 0xd63f0200, "wrong stack check")
                    stack_calls.add(i+2)
            if name in regs:
                raw_registers.add(name)
                register_pairs += 1
                if caller in names:
                    uses.add((names[caller], regs[name]))
                else:
                    lifetime[caller] += 1
        else:
            check(tag in (0x3d, 0x4c) and seg in (2, 3, 6) and name not in regs and name not in names,
                  "unclassified code reference")
    flush()
    check(pending is None and (static, imported, branches) == (824_063, 225, 1_426_406),
          "incomplete relocation scan")
    check(patched.cast("B") == code, "changed instructions outside relocations")
    check(raw_registers == regs.keys() and register_pairs == 36_892,
          "missing register references")
    check(lifetime == {"_model_init": 442, "_model_fini": 108} and
          callers == {"_model_init": 2, "_model_main": 1}, "unexpected helper references")
    check({i for i, word in enumerate(actual)
           if word & 0xfe000000 == 0xd6000000 and word != 0xd65f03c0} == stack_calls
          and len(stack_calls) == 72, "unrecognized indirect branch")
    return dict(static_pairs=static, import_pairs=imported, register_pairs=register_pairs,
                lifetime_pairs=dict(lifetime), branches=branches, generated_calls=generated_calls,
                helper_calls=dict(callers), stack_import_calls=len(stack_calls),
                **graph_coverage(report, uses, calls))



def check_link(path, obj, starts, labels, sizes, report):
    data, digest = pinned(path, 53_000_000, LINKS, "linked model")
    link = Mach(data, 2)
    common, addresses, code, bodies = linked_image(link, sizes, labels, starts, obj.sections[1].size)
    metrics = relocation_check(obj, link, labels, starts, common, addresses, code, report)
    # Rows in register-ID order, giving each root's linked half-open interval.
    ranges = []
    for register in report["registers"]:
        name = "_z"+register.replace("z", "zz")
        addr = common[name]
        ranges.append([addr, addr+sizes[name][0]])
    return dict(image=LINKS[digest], sha256=digest, text_base=addresses[labels[0]],
                distinct_linked_bodies=bodies, **metrics, ranges=ranges)


def audit(model, object_file, support, links):
    check(1 <= len(links) <= len(LINKS), "expected one or both pinned executables")
    data, support_digest = pinned(support, 2_000_000, SUPPORT, "hidden register report")
    report = json.loads(data)
    source, digest = pinned(model, 170_000_000, (MODEL, SNAPSHOT), "generated model")
    if digest == SNAPSHOT:
        source = gzip.decompress(source)
        check(sha256(source).hexdigest() == MODEL, "changed uncompressed model")
    layouts = declarations(source, report["registers"])
    del source
    obj = Mach(pinned(object_file, 80_000_000, (OBJECT,), "model object")[0], 1)
    check(len(obj.symbols) == len({s[0] for s in obj.symbols}) == 337_026 and
          [s.name for s in obj.sections[1:] if s.count] == [b"__text", b"__compact_unwind"],
          "unexpected object symbols or relocations")
    sizes = common_layout(obj, layouts)
    starts, labels = function_ranges(obj)
    results = [check_link(path, obj, starts, labels, sizes, report) for path in links]
    check(len({r["sha256"] for r in results}) == len(results), "duplicate model image")
    return dict(model=MODEL, object=OBJECT, support=support_digest, graph=GRAPH, functions=len(starts),
                relocated_words=obj.sections[1].count, text_bytes=obj.sections[1].size,
                register_roots=len(layouts), register_bytes=sum(size for size, _ in layouts.values()),
                common_symbols=len(sizes), links=results,
                scope="static roots and direct references, excluding pointees, runtime and execution semantics")


def _observed(function, *args):
    try:
        function(*args)
    except ValueError as error:
        return str(error)
    return ""


def storage_controls(object_file=None, links=(), support=None, model=None):
    """Observe changes after the input pins. Mutations stay in private memory."""
    with TemporaryDirectory(prefix="sail-storage-") as folder:
        path = Path(folder)/"changed"
        path.write_bytes(b"changed")
        pins = [_observed(pinned, path, 1024, digests, "input") for digests in
                (LINKS, SUPPORT, (MODEL, SNAPSHOT), (OBJECT,))]
    count = int(run_checker(CHECKER, ["pins"], [encoded(pins)]))
    check(model is None, "model is not a control input")
    if not (object_file or links or support):
        return dict(rejected_pins=count)
    check(object_file and support and links and len(links) == 1, "expected object, link and support")
    obj = Mach(pinned(object_file, 80_000_000, (OBJECT,), "model object")[0], 1)
    data, digest = pinned(links[0], 53_000_000, LINKS, "linked model")
    link = Mach(data, 2)
    report = json.loads(pinned(support, 2_000_000, SUPPORT, "hidden register report")[0])
    starts, labels = function_ranges(obj)
    sizes = common_layout(obj, {})
    common, addresses, code, bodies = linked_image(link, sizes, labels, starts, obj.sections[1].size)
    section = link.sections[10]
    width, align, skew, sites = json.loads(run_checker(CHECKER, ["plan"], []))
    observed = [_observed(common_layout, obj, {"_zPSTATE": (width, align)})]
    for changed in (dict(common, _zSP_EL0=common["_zPSTATE"]), dict(common, _zR0=common["_zR0"]+skew)):
        observed.append(_observed(disjoint, sizes, changed, section.address, section.size))

    # Retain the first branch and the first reference to a register in
    # descending relocation order. Always restore the linked code.
    regs = {"_z"+name.replace("z", "zz") for name in report["registers"]}
    actual = code.cast("I")
    todo = {tag: (step, mask) for tag, step, mask in sites}
    results = {}
    for pc, info in obj.relocations(obj.sections[1]):
        tag = info >> 24
        if tag not in todo or (tag == 0x5d and obj.symbols[info & 0xffffff][0] not in regs):
            continue
        step, mask = todo.pop(tag)
        index = pc//4 + step
        actual[index] ^= mask
        try:
            results[tag] = _observed(relocation_check, obj, link, labels, starts, common, addresses, code, report)
        finally:
            actual[index] ^= mask
        if not todo:
            break
    ordered = observed + [results[tag] for tag, _, _ in sites if tag in results]
    run_checker(CHECKER, ["linked"], [encoded(ordered)])
    return dict(link=digest, bodies=bodies, rejected=observed + list(results.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", help="check pins, optionally mutate one pinned link")
    parser.add_argument("--model", type=Path, help="pinned armv9.c or compressed snapshot")
    parser.add_argument("--object", type=Path, dest="object_file")
    parser.add_argument("--support", type=Path, help="support.json or registers.json")
    parser.add_argument("--link", type=Path, action="append", dest="links")
    args = vars(parser.parse_args())
    if args.pop("controls"):
        print(json.dumps(storage_controls(**args), indent=2))
    else:
        if not all(args.values()):
            parser.error("expected --object, --support, --model and at least one --link")
        print(json.dumps(audit(**args), sort_keys=True, indent=2))
