"""Controls for sail_heap. Use --build only with a trusted local compiler output.

--run checks the wire data independently and never loads any archive code.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import pack, pack_into, unpack, unpack_from
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import sail_heap as heap
else:
    import sail_heap as heap


class Guards(unittest.TestCase):
    def test_index(self):
        for use in [b"op.data[i]", b"(rop->data) + n", b"rop->data[m]", b"z_Z.data[31]"]:
            self.assertEqual(heap.guard_vector(use).count(b"sail_heap_index("), 1)
        with self.assertRaisesRegex(ValueError, "unsupported"):
            heap.guard_vector(b"z_Z.data[i++]")
        with self.assertRaisesRegex(ValueError, "uncovered"):
            heap.guard_vector(b"f(op.data[i], op.data)")
        with self.assertRaisesRegex(ValueError, "different generated model"):
            heap.guard_model(b"changed")

    def test_header(self):
        data = heap.guard_runtime(b"mpz_init(*p->bits); mpz_add(*p->bits,*x.bits,*y.bits);")
        self.assertEqual(data.count(b"sail_heap_bits("), 4)
        self.assertEqual(data.count(b"sail_heap_bits(p->bits, 1)"), 1)

    def test_input(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path/"heap.bin").symlink_to("absent")
            with self.assertRaisesRegex(ValueError, "invalid heap"):
                heap.validate(path)
        with self.assertRaisesRegex(ValueError, "short frame"):
            heap.decode(b"", pack("<12Q", 2, 2, 1, 1, 0, 1, 1, 64, 64, 0, 1, 1), 2)


# Start a fresh model for every control. Both the vector and GMP hooks are
# exercised. Positive controls use the same close path as the observed run.
PROBE = r"""
#define main adapter_main
#include "vector_sail.c"
#undef main
#include <limits.h>
#include "sail_heap.h"
extern void sail_heap_free(void *);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    sail_heap_install();
    boot();
    mpz_ptr x = *z_Z.data[0].bits, y = *z_Z.data[1].bits;
    mpz_set_ui(x, 1);
    mpz_set_ui(y, 2);
    sail_heap_open();
    switch (argv[1][0]) {
    case '0': break;
    case '1': mpz_realloc2(x, 4096); break;
    case '2': z_Z.data[1].bits = z_Z.data[0].bits; break;
    case '3': ++z_Z.len; break;
    case '4': x->_mp_size = INT_MIN; break;
    case '5': ++x->_mp_alloc; break;
    case '6': *y = *x; break;
    case '7': sail_heap_index(z_Z.data, z_Z.len, sizeof(lbits), z_Z.len); break;
    case '8': sail_heap_bits(z_Z.data, 0); break;
    case '9': sail_heap_free(z_Z.data[0].bits); z_Z.data[0].bits = NULL; break;
    case 'a': z_Z.data = NULL; break;
    case 'b': sail_heap_index(z_Z.data, SIZE_MAX, sizeof(lbits), 0); break;
    case 'c': sail_heap_bits(&z_Z, 0); break;
    case 'd': sail_heap_free(&z_Z); break;
    case 'e': sail_heap_stack(&z_Z); break;
    default: return 2;
    }
    sail_heap_step();
    sail_heap_close();
    return 0;
}
"""


def live(build, gmp):
    check = heap.check
    cases = {
        "0": None, "1": None, "2": "shared indirect storage", "3": "indirect address or extent",
        "4": "integer used length", "5": "indirect address or extent", "6": "shared indirect storage",
        "7": "vector index or extent", "8": "bits header", "9": "unknown or retired allocation",
        "a": "unknown or retired allocation", "b": "vector index or extent",
        "c": "unknown or retired allocation", "d": "untracked free", "e": "step state",
    }
    with TemporaryDirectory(prefix="heap-live-") as tmp:
        path = Path(tmp).resolve()
        prog = path/"probe"
        source = path/"probe.c"
        source.write_text(PROBE)
        for name in ("sail_heap.h", "sail_heap.c"):
            check((build/name).read_bytes() == (heap.HERE/name).read_bytes(), "changed heap monitor")
        objects = ["heap_model.o", "heap_sail.o", "heap_rts.o", "elf.o", "sail_failure.o"]
        subprocess.run(["clang", "-I", str(gmp.resolve()/"include"), "-I", ".", "-DHAVE_SETCONFIG",
                        "-DMAKOTO_SAIL_TRACE", "-DMAKOTO_SAIL_CONTINUOUS", "-O2", "-o", str(prog),
                        str(source), "sail_heap.c", *objects, "-L", str(gmp.resolve()/"lib"),
                        "-lgmp", "-lz"], cwd=build, check=True)
        for key, reason in cases.items():
            folder = path/key
            folder.mkdir()
            result = subprocess.run([prog, key], cwd=folder, capture_output=True)
            counters = folder/"heap-counts.bin"
            if reason is None:
                check(result.returncode == 0 and counters.is_file(), f"failed control {key}: {result.stderr!r}")
                values = dict(zip(heap.FIELDS, unpack("<12Q", counters.read_bytes())))
                changes = int(key == "1")
                check(values["samples"] == 2 and values["changes"] == changes and
                      values["snapshots"] == 1+changes, "missing live transition")
            else:
                message = f"Sail heap: {reason} at sample 1\n".encode()
                check(result.returncode == 1 and message in result.stderr and not counters.exists(),
                      f"failed negative control {key}: {result.stderr!r}")
    return {"passed": 2, "rejected": len(cases)-2}


def wire(run, samples):
    heap.validate(run, samples)
    data = heap.storage.read_regular(run/"heap.bin", heap.MAX_HEAP, "invalid heap snapshots")
    counts = heap.storage.read_regular(run/"heap-counts.bin", 96, "invalid heap counters")
    heap.decode(data, counts, samples)
    rejected = []

    def reject(label, raw=data, stats=counts):
        try:
            heap.decode(raw, stats, samples)
        except ValueError:
            rejected.append(label)
            return
        raise ValueError("accepted "+label)

    def edit(start, **fields):
        changed = bytearray(data)
        for name, value in fields.items():
            i = ("root", "kind", "parent", "birth", "base", "size", "align", "used", "length").index(name)
            pack_into("<Q", changed, start+8*i, value)
        return changed

    first = 16
    second = 32+72*unpack_from("<Q", data, 8)[0]
    vector = first+72*heap.ROOTS
    static = unpack_from("<Q", data, first+32)[0]
    roots = [unpack_from("<Q", data, first+72*j+32)[0] for j in range(heap.ROOTS)]
    common = min(roots)-heap.COMMON_PREFIX
    reject("short frame", data[:second-17])
    reject("short footer", data[:-1])
    reject("trailing byte", data+b"\0")
    reject("frame time", data[:second-16]+pack("<Q", 0)+data[second-8:])
    reject("frame length", data[:8]+pack("<Q", 2**64-1)+data[16:])
    reject("birth chronology", edit(vector, birth=heap.ROOTS+1))
    reject("register order", edit(first, root=1))
    reject("allocation sharing", edit(vector, birth=1))
    reject("static alias", edit(vector, base=static, used=static))
    reject("common prefix", edit(vector, base=common, used=common))
    reject("linked placement", edit(first, base=1 << 50, used=1 << 50))
    reject("stale register", edit(second, base=1 << 50, used=1 << 50))
    reject("type", edit(vector, kind=0))
    reject("parent", edit(vector, parent=heap.ROOTS+1))
    reject("owner", edit(vector, root=heap.ROOTS))
    reject("interior", edit(vector, used=1))
    reject("overflow", edit(vector, base=2**64-8, used=2**64-8))
    reject("extent", edit(vector, length=0))
    reject("alignment", edit(vector, align=0))
    reject("missing counters", stats=counts[:-8])
    for i in range(len(heap.FIELDS)):
        changed = bytearray(counts)
        pack_into("<Q", changed, 8*i, int(unpack_from("<Q", counts, 8*i)[0] == 0))
        reject(heap.FIELDS[i], stats=changed)
        if samples == heap.FULL_COUNTS[0]:
            # Plausible edits such as one fewer vector guard can still pass
            # the generic consistency inequalities.
            pack_into("<Q", changed, 8*i, heap.FULL_COUNTS[i]-1)
            reject("decrement "+heap.FIELDS[i], stats=changed)
    return {"rejected": rejected}


def image(build, run):
    """Bind the placement profile to the actual linked Mach-O symbols."""
    storage, check = heap.storage, heap.check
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
    check(section.name == b"__common" and section.size == heap.COMMON_BYTES and
          min(ordered) == section.address+heap.COMMON_PREFIX and heap.placement(ordered) == heap.PLACEMENT,
          "different register image layout")
    data = storage.read_regular(run/"heap.bin", heap.MAX_HEAP, "invalid heap snapshots")
    lo = min(s.address for s in link.sections[1:])
    hi = max(s.address+s.size for s in link.sections[1:])
    pos, slides = 0, set()
    for _ in heap.LAYOUTS:
        _, n = unpack_from("<QQ", data, pos)
        pos += 16
        for i in range(n):
            _, _, _, _, addr, size, *_ = unpack_from("<9Q", data, pos)
            pos += 72
            if i < heap.ROOTS:
                slides.add(addr-ordered[i])
                check(len(slides) == 1 and (addr-ordered[i]) % 16384 == 0, "different image slide")
            else:
                slide, = slides
                check(addr+size <= slide+lo or slide+hi <= addr, "indirect alias of linked sections")
    return dict(roots=len(ordered), common_symbols=len(sizes), common_bytes=section.size,
                placement=heap.PLACEMENT)


if __name__ == "__main__":
    if "--build" in sys.argv or "--run" in sys.argv:
        cli = argparse.ArgumentParser(description=__doc__)
        cli.add_argument("--build", type=Path, help="trusted local step_capture build directory")
        cli.add_argument("--gmp", type=Path, default=heap.GMP)
        cli.add_argument("--run", type=Path)
        cli.add_argument("--samples", type=int, default=20069980)
        args = cli.parse_args()
        output = {}
        if args.build:
            output["live"] = live(args.build, args.gmp)
        if args.run:
            output["wire"] = wire(args.run, args.samples)
        if args.build and args.run:
            output["image"] = image(args.build, args.run)
        print(json.dumps(output, indent=2))
    else:
        unittest.main()
