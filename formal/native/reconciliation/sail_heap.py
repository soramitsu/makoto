"""Generate the pinned Sail model's register storage monitor.

Instrument the generated C, keeping the ordinary input files intact. A
header is generated from the boot model alone, never from recorded data.
This audit trusts the C ABI, valid C object provenance, libc allocator,
GMP contract, generated C translation and the absence of races. A boundary
snapshot cannot by itself rule out transient intra-instruction violations.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import iter_unpack, pack, pack_into, unpack, unpack_from
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import vector_storage as storage
else:
    import vector_storage as storage

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from core_binding import run_checker
sys.path.pop(0)

HERE = Path(__file__).resolve().parent
check = storage.check
GMP = Path("/opt/homebrew/opt/gmp")
HEADER = b'#include "sail_heap.h"\n'
# The pinned generated code uses only these pure lvalues and scalar indices.
INDEX = re.compile(rb"((?:\w+\.)?\w+\.|rop->|\(&\w+\)->|\(&\(\(&\w+\)->\w+\)\)->)data\[(\w+)\]")
EXTRA = re.compile(rb"\(rop->data\)(?:\[(i)\]| \+ ([imn]))")


def guard_vector(line):
    def guarded(base, index):
        ptr = base + b"data"
        return ptr + b"[sail_heap_index(" + ptr + b"," + base + b"len,sizeof(*" + ptr + b")," + index + b")]"

    def extra(m):
        return guarded(b"rop->", m[1]) if m[1] else b"(&"+guarded(b"rop->", m[2])+b")"

    uses = len(re.findall(rb"(?:->|\.)data\b", line))
    line, a = INDEX.subn(lambda m: guarded(m[1], m[2]), line)
    line, b = EXTRA.subn(extra, line)
    if a+b:
        check(line.count(b"data[") == line.count(b"sail_heap_index(") == a+b == uses,
              "uncovered vector index")
    else:
        check(re.fullmatch(rb"(?:rop->data = (?:NULL|sail_new_array\((?:struct )?\w+, (?:rop->len|len)\));"
                           rb"|if \(rop->data == op.data\) \{|if \(rop->data != NULL\) sail_free\(rop->data\);)",
                           line.strip()), "unsupported vector pointer use")
    return line


def guard_model(model):
    check(sha256(model).hexdigest() == storage.MODEL, "different generated model")
    lines = []
    end = 0
    for match in re.finditer(rb"(?:->|\.)data\b", model):
        if match.start() < end:
            continue
        start = model.rfind(b"\n", 0, match.start()) + 1
        lines.append(model[end:start])
        end = model.index(b"\n", match.end())
        lines.append(guard_vector(model[start:end]))
    lines.append(model[end:])
    result = HEADER+b"".join(lines)
    return result


def allocation_flags(gmp):
    return ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG",
            "-Dmalloc=sail_heap_alloc", "-Dfree=sail_heap_free", "-Dcalloc=sail_heap_calloc",
            "-Drealloc=sail_heap_realloc"]


def compile_model(work, gmp):
    flags = allocation_flags(gmp)
    subprocess.run(flags+["-O0", "-w", "-Dmain=armv9main", "-c", "heap_model.c"],
                   cwd=work, check=True)
    return flags


def register_header(model):
    # Emit the actual type declarations including all nested fields in
    # TSTATE and the active arm of the optional emulator opcode.
    rows = sorted(re.findall(rb"// register (\w+)\n((?:struct |enum )?\w+) (z\w+);", model))
    layouts = storage.declarations(model, [n.decode() for n, _, _ in rows])
    bodies, known = {}, []
    for m in re.finditer(rb"^(struct|enum) (\w+) \{", model[:model.index(b"// register ")], re.M):
        end = model.index(b"\n};" if model[m.end()] == 10 else b"};", m.end())
        bodies[m[2]] = model[m.start():end+(3 if model[m.end()] == 10 else 2)].decode()
    emitted = set()

    def define(kind):
        tag = kind.split()[-1].encode()
        if tag in emitted or tag not in bodies:
            return
        emitted.add(tag)
        body = bodies[tag]
        for sub in re.findall(r"(?:^\s*|\{ )(?:enum |struct )?(\w+) [*]?\w+;", body, re.M):
            define(sub)
        known.append(body)
        if tag.startswith(b"zz5vec"):
            known.append(f"typedef struct {tag.decode()} {tag.decode()};")

    roots, visits = [], []
    for index, (_, typ, symbol) in enumerate(rows):
        kind, name = typ.decode(), symbol.decode()
        define(kind)
        size, alignment = layouts["_"+name]
        known.append(f"extern {kind} {name};")
        known.append(f'_Static_assert(sizeof({name}) == {size} && _Alignof({kind}) == '
                     f'{alignment}, "register layout");')
        roots.append(f"    add_root({index}, &{name}, {size}, {alignment});")

        def inspect(path, key):
            if key == "sail_int":
                visits.append(f"    integer({index}, {index+1}, {path});")
            elif key == "lbits":
                visits.append(f"    long_bits({index}, {index+1}, &{path});")
            elif key.startswith("zz5vec"):
                elem = re.search(r"(?:struct )?(\w+) \*data;", bodies[key.encode()])[1]
                if elem not in ("bool", "uint64_t", "sail_int", "lbits"):
                    check(re.fullmatch(r"struct \w+ \{\s*uint64_t zbits;\s*\};",
                                       bodies[elem.encode()]), "unexpected indirect vector element")
                call = dict(lbits="BITS", sail_int="INT").get(elem, "PLAIN")
                visits.append(f"    VECTOR_{call}({index}, {path});")
            elif key == "struct zoptionzIbzK":
                visits.append(f"    option({index}, &{path}.kind, &{path}.zSomezIbzK);")
            elif key.startswith("struct ") and not key.startswith("struct zoption"):
                for field_kind, field in re.findall(r"\b(\w+) (z\w+);", bodies[key[7:].encode()]):
                    inspect(path+"."+field, field_kind)

        inspect(name, kind)
    check(len(roots) == 1391 and len(visits) == 68+30+12+1, "changed dynamic register layout")
    return ("\n".join(known+["static void roots(void) {", *roots, "}",
                             "static void descendants(void) {", *visits, "}", ""])).encode()


def guard_runtime(source):
    # Instrument every explicit lbits header dereference, including copies.
    # Two addresses passed through the fast RAM wrappers are stack locals.
    if b"mpz_t addr_bv;" in source:
        for old, new in ((b"mpz_set_ui(addr_bv, addr.bits);", b"\n    sail_heap_stack(&addr_bv);"),
                         (b"mpz_clear(addr_bv);", b"\n    sail_heap_stack(NULL);")):
            check(source.count(old) == 2, "unknown borrowed headers")
            source = source.replace(old, old+new)

    def guard(m):
        init = int(source[max(0, m.start()-30):m.start()].endswith((b"mpz_init(", b"mpz_init_set_ui(")))
        return b"*((mpz_t *)sail_heap_bits("+m[1]+b", "+str(init).encode()+b"))"
    data = re.sub(rb"\*(\w+(?:\.|->)bits)\b", guard, source)
    return HEADER+data


def prepare(work):
    model = (work/"armv9.c").read_bytes()
    guarded = guard_model(model)
    check(sha256(guarded).hexdigest() == "50171b3fd31ba6d84a9bb4f87236be86e206cb972a4260351738a38798da7ead"
          and guarded.count(b"sail_heap_index(") == 516, "unexpected model guards")
    (work/"heap_model.c").write_bytes(guarded)
    roots = register_header(model)
    check(sha256(roots).hexdigest() == "58a48af2434dac846ba8d8f8381ed663b375182fa22b4a69b266ef9243308173",
          "different register declarations")
    (work/"sail_heap_data.h").write_bytes(roots)
    for name in ("sail_heap.h", "sail_heap.c"):
        (work/name).write_bytes((HERE/name).read_bytes())
    for name in ("sail.c", "rts.c"):
        raw = (work/name).read_bytes()
        guarded = guard_runtime(raw)
        check(guarded.count(b"sail_heap_bits(") == (160 if name == "sail.c" else 8),
              "different long bit accesses")
        if name == "sail.c":
            check(sha256(guarded).hexdigest() ==
                  "1ba0ae4941100040580c226010dcf839182751d70e5df7003cf6508584c6394c",
                  "different Sail arithmetic runtime")
        (work/("heap_"+name)).write_bytes(guarded)


def link_model(work, gmp, flags):
    common = ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG", "-O2"]
    subprocess.run(flags+["-O2", "-c", "heap_sail.c", "heap_rts.c", "elf.c", "sail_failure.c"],
                   cwd=work, check=True)
    prog = work.resolve()/"sail-steps"
    subprocess.run(common+["-DMAKOTO_SAIL_TRACE", "-DMAKOTO_SAIL_CONTINUOUS", "-o", str(prog),
                           "vector_sail.c", "sail_heap.c", "heap_model.o", "heap_sail.o",
                           "heap_rts.o", "elf.o", "sail_failure.o", "-L", str(gmp.resolve()/"lib"),
                           "-lgmp", "-lz"], cwd=work, check=True)
    return prog


def build(work, gmp):
    return link_model(work, gmp, compile_model(work, gmp))


# The two observed ownership forests differ only on the first instruction.
# Pin every canonical row, including birth, type and owner, independent of
# the allocator's choice of addresses. Reject additional epochs until
# reviewed. These digests describe this workload, not all Arm executions.
ROOTS = 1391
# Independent of ASLR. The trusted local build test derives these from
# the linked symbol table, including storage between register objects.
COMMON_PREFIX, COMMON_BYTES = 64, 4314679
PLACEMENT = "b503123037ae02b1783e43a58445a93d7a1a38ee3e0343288f9b448f23ecf006"
LAYOUTS = (
    (0, "67822ed1bade7c6f1134d84e3da56fff6ec302e49f0d288d61197cbc4ee3165c"),
    (1, "e19e1b18d8cf98dc5b36e6dbde9b47036584266ee5c905fbf336f1ce6d0ce6ee"),
)
FIELDS = ("samples", "snapshots", "allocations", "resizes", "retirements", "peak", "live",
          "indices", "headers", "borrows", "changes", "steps_with_changes")
# Address-independent totals for the full pinned capture with the guarded
# observer. A shortened diagnostic has its own sample count and ABI checks.
# This is a recording identity. It cannot attest to how a log was produced.
FULL_COUNTS = (20_069_980, 2, 2_052_393_225, 35_803, 2_052_316_797, 76_443, 76_428,
               6_014_708_509, 83_309_045_052, 51_333, 1, 1)
MAX_HEAP = len(LAYOUTS)*(16+32768*72)+16


def monitor(mode, *data):
    return run_checker("reconciliation/heap_monitor", [mode], data)


def placement(addresses):
    start = min(addresses)
    return sha256(b"".join(pack("<Q", a-start) for a in addresses)).hexdigest()


def _snapshot(rows, previous, high):
    counts = [0]*4
    layout, owners, spans = sha256(), {}, []
    capacity = 0
    for index, (root, kind, parent, birth, addr, size, align, used, length) in enumerate(rows):
        check(0 < addr and 0 < size and addr+size < 1 << 64 and align in (1, 4, 8)
              and addr % align == size % align == 0, "invalid extent or alignment")
        check(used == addr and length == size, "different allocation and access extents")
        check(birth not in owners and birth <= high, "invalid or shared allocation")
        if index < ROOTS:
            check((root, kind, parent, birth) == (index, 0, 0, index+1), "different static register bank")
        else:
            check(birth > ROOTS and 1 <= kind <= 3, "invalid allocation type")
            check(0 < parent <= index, "invalid parent index")
            earlier = rows[parent-1]
            check(earlier[0] == root and earlier[1] < kind and earlier[5] >= 16,
                  "wrong owner or parent type")
            if kind != 1:
                check(align == 8 and (kind != 2 or size == 16), "malformed GMP storage")
            capacity += size
        identity = root, kind, addr, size, align
        check(previous.get(birth, identity) == identity, "live allocation changed identity")
        owners[birth] = identity
        spans.append((addr, addr+size))
        counts[kind] += 1
        layout.update(pack("<6Q", root, kind, parent, birth, size, align))
    spans.sort()
    check(all(x[1] <= y[0] for x, y in zip(spans, spans[1:])), "overlapping live storage")
    roots = [r[4] for r in rows[:ROOTS]]
    common = min(roots)-COMMON_PREFIX
    check(common > 0 and placement(roots) == PLACEMENT, "different linked register placement")
    check(all(r[4]+r[5] <= common or common+COMMON_BYTES <= r[4] for r in rows[ROOTS:]),
          "indirect storage aliases model common section")
    return owners, dict(zip(("roots", "vectors", "mpz_headers", "limb_arrays"), counts),
                        bytes=capacity, layout_sha256=layout.hexdigest())


def decode(data, counts, samples):
    """Check the compact wire records independently of the C writer.

    The counters are statements of the monitor. These records cannot prove
    that the producer performed every check. Bind the same bytes to a fresh
    execution of the generated adapter for that additional evidence.
    """
    check(type(samples) is int and 0 <= samples < 2**64 and len(counts) == 96,
          "bad heap sample request or counters")
    request = pack("<13Q", samples, *FULL_COUNTS)
    high = int(monitor("counts", counts, request))
    counters = unpack("<12Q", counts)
    peak, live = counters[5:7]
    pos, previous, layouts = 0, {}, []
    for step, digest in LAYOUTS:
        check(pos+16 <= len(data), "short frame prefix")
        when, count = unpack_from("<QQ", data, pos)
        pos += 16
        end = pos + count*72
        check(step == when < samples and ROOTS <= count <= 32768 and count-ROOTS <= peak
              and end <= len(data), "invalid frame extent or time")
        rows = list(iter_unpack("<9Q", data[pos:end]))
        previous, summary = _snapshot(rows, previous, high)
        check(summary["layout_sha256"] == digest, "different register storage forest")
        layouts.append(dict(summary, step=step))
        pos = end
    check(len(previous)-ROOTS <= live and data[pos:] == pack("<QQ", samples, 0),
          "invalid final storage or footer")
    return dict(zip(FIELDS, counters), layouts=layouts,
                heap_sha256=sha256(data).hexdigest(), counts_sha256=sha256(counts).hexdigest())


def validate(folder, samples=20069980):
    data = storage.read_regular(folder/"heap.bin", MAX_HEAP, "invalid heap snapshots")
    counts = storage.read_regular(folder/"heap-counts.bin", 96, "invalid heap counters")
    return decode(data, counts, samples)


def source_controls():
    observations = bytearray()
    for item in monitor("probes").splitlines():
        action, value = item.split(b" ", 1)
        try:
            if action == b"vector":
                output = guard_vector(value)
            elif action == b"model":
                output = guard_model(value)
            elif action == b"runtime":
                output = guard_runtime(value)
            elif action == b"symlink":
                with TemporaryDirectory() as tmp:
                    path = Path(tmp)
                    (path/"heap.bin").symlink_to(value.decode())
                    validate(path)
                    output = b""
            elif action == b"frame":
                words = list(map(int, value.split()))
                decode(b"", pack("<12Q", *words), words[0])
                output = b""
            else:
                raise RuntimeError("unknown heap source control")
        except ValueError as error:
            ok, output = False, str(error).encode()
        else:
            ok = True
        observations.extend(pack("<2Q", ok, len(output))+output)
    print(monitor("source", observations).decode(), end="")


def live(build, gmp):
    """Link the checker-owned probe only against a trusted local build."""
    with TemporaryDirectory(prefix="heap-live-") as tmp:
        path = Path(tmp).resolve()
        prog = path/"probe"
        source = HERE/"heap_monitor/probe.c"
        for name in ("sail_heap.h", "sail_heap.c"):
            check((build/name).read_bytes() == (HERE/name).read_bytes(), "changed heap monitor")
        objects = ["heap_model.o", "heap_sail.o", "heap_rts.o", "elf.o", "sail_failure.o"]
        subprocess.run(["clang", "-I", str(gmp.resolve()/"include"), "-I", ".", "-DHAVE_SETCONFIG",
                        "-DMAKOTO_SAIL_TRACE", "-DMAKOTO_SAIL_CONTINUOUS", "-O2", "-o", str(prog),
                        str(source), "sail_heap.c", *objects, "-L", str(gmp.resolve()/"lib"),
                        "-lgmp", "-lz"], cwd=build, check=True)
        records = bytearray()
        for key in monitor("keys").decode():
            folder = path/key
            folder.mkdir()
            result = subprocess.run([prog, key], cwd=folder, capture_output=True)
            counters = folder/"heap-counts.bin"
            raw = counters.read_bytes() if counters.is_file() else b""
            records.extend(pack("<Qq3Q", ord(key), result.returncode, counters.exists(),
                                len(raw), len(result.stderr)))
            records.extend(raw)
            records.extend(result.stderr)
        return json.loads(monitor("live", records))


def wire(run, samples):
    """Observe the independent wire decoder on each proposed edit."""
    validate(run, samples)
    data = storage.read_regular(run/"heap.bin", MAX_HEAP, "invalid heap snapshots")
    counts = storage.read_regular(run/"heap-counts.bin", 96, "invalid heap counters")
    decode(data, counts, samples)
    refusals = bytearray()
    for line in monitor("wire", data, counts).splitlines():
        which, length, *fields = line.split()
        check(which in (b"data", b"counts"), "invalid heap edit")
        changed = bytearray(data if which == b"data" else counts)
        size = int(length)
        del changed[size:]
        changed.extend(bytes(size-len(changed)))
        for offset, value in zip(fields[::2], fields[1::2], strict=True):
            pack_into("<Q", changed, int(offset), int(value))
        try:
            decode(changed if which == b"data" else data,
                   changed if which == b"counts" else counts, samples)
        except ValueError:
            refusals.append(1)
        else:
            refusals.append(0)
    return json.loads(monitor("verify", data, counts, refusals))


def image(build, run):
    """Read linked Mach-O symbols separately from the snapshot checks."""
    model = (build/"armv9.c").read_bytes()
    check(sha256(model).hexdigest() == storage.MODEL, "different generated model")
    names = sorted(n.decode() for n in re.findall(rb"// register (\w+)\n", model))
    decl = storage.declarations(model, names)
    sizes = storage.common_layout(storage.Mach((build/"heap_model.o").read_bytes(), 1), decl)
    link = storage.Mach((build/"sail-steps").read_bytes(), 2)
    section = link.sections[10]
    symbols = {name: address for name, _, index, _, address in link.symbols if index == 10}
    storage.disjoint(sizes, symbols, section.address, section.size)
    ordered = [symbols["_z"+name.replace("z", "zz")] for name in names]
    data = storage.read_regular(run/"heap.bin", MAX_HEAP, "invalid heap snapshots")
    lo = min(s.address for s in link.sections[1:])
    hi = max(s.address+s.size for s in link.sections[1:])
    header = pack("<5Q", section.address, section.size, len(sizes), lo, hi)+PLACEMENT.encode()+section.name
    return json.loads(monitor("image", header, b"".join(pack("<Q", a) for a in ordered), data))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--controls", action="store_true", required=True)
    cli.add_argument("--build", type=Path, help="trusted local step_replay build directory")
    cli.add_argument("--gmp", type=Path, default=GMP)
    cli.add_argument("--run", type=Path, help="recorded model data, never executed")
    cli.add_argument("--samples", type=int, default=FULL_COUNTS[0])
    args = cli.parse_args()
    report = {}
    if args.build:
        report["live"] = live(args.build, args.gmp)
    if args.run:
        report["wire"] = wire(args.run, args.samples)
    if args.build and args.run:
        report["image"] = image(args.build, args.run)
    if report:
        print(json.dumps(report, indent=2))
    else:
        source_controls()
