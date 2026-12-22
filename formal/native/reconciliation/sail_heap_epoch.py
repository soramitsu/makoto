"""Run an isolated first instruction with GMP allocation callbacks.

Use a trusted, fresh step_capture build. No part of the live model, input or
archive is modified. The only additional observations are at the instrumented
runtime boundaries. Neither the allocator's machine instructions nor GMP's
internal loads and stores are traced. A new lifetime can have the same
address as its predecessor. CLAIM records capacity before GMP republishes
the header and has zero placeholders for the used count and value.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from struct import iter_unpack, pack, unpack, unpack_from
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import sail_heap as heap
else:
    import sail_heap as heap

read = heap.storage.read_regular
check = heap.check
FILES = ("arm_snapshot.h sail.h rts.h vector_sail.c vector_trace.h sail_heap.h sail_heap.c "
         "vector_continuous.h sail_heap_data.h step_stream.h heap_sail.c heap_model.o "
         "heap_rts.o elf.o sail_failure.o sail_failure.h").split()
MANIFEST = "1cfa15366ebad5f999e7631f1fffe8302921bd734914045e55d2754efac2c3c1"
REQUEST = "eeeacff2fd1bbebe83e5f15a0f6f00f34b95dbe00135defb48bd09dc9ad45dec"
OPENING = "4b6c0303b5f1e3f0e0487684b387a72c472fcf3412ec682460bc686c6cf6204a"


def prepare(build, work):
    inventory = sha256()
    for name in FILES:
        blob = read(build/name, 96 << 20 if name == "heap_model.o" else 1 << 20, "bad "+name)
        inventory.update(sha256(blob).digest())
        (work/name).write_bytes(blob)
    check(inventory.hexdigest() == MANIFEST, "different step build")
    observer = work/"sail_heap_epoch.c"
    observer.write_bytes((heap.HERE/observer.name).read_bytes())
    header = work/"vector_continuous.h"
    text = header.read_text()
    for old, new in (
        ("    sail_heap_install();",
         "    extern void epoch_install(void), epoch_begin(void), epoch_end(void);\n"
         "    sail_heap_install();\n    epoch_install();"),
        ("        zstep_model(UNIT);",
         "        epoch_begin();\n        zstep_model(UNIT);\n        epoch_end();"),
        ("        if (z_PC == target) {",
         "        step_close();\n        sail_heap_close();\n        return 0;\n        if (z_PC == target) {"),
    ):
        check(text.count(old) == 1, "changed adapter hook")
        text = text.replace(old, new)
    header.write_text(text)


def compile_observer(work, gmp):
    names = ["-Dadd_int=original_add", "-Dsub_int=original_sub", "-Dcopy_sail_int=original_copy",
             "-Dget_slice_int=original_slice"]
    subprocess.run(heap.allocation_flags(gmp)+names+["-O2", "-c", "heap_sail.c"], cwd=work, check=True)
    path = work.resolve()/"epoch-probe"
    subprocess.run(["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG",
                    "-DMAKOTO_SAIL_TRACE", "-DMAKOTO_SAIL_CONTINUOUS", "-O2", "-o", str(path),
                    "vector_sail.c", "sail_heap_epoch.c", "heap_model.o", "heap_sail.o", "heap_rts.o",
                    "elf.o", "sail_failure.o", "-L", str(gmp.resolve()/"lib"), "-lgmp", "-lz"],
                   cwd=work, check=True)
    return path


def expected():
    # 0 BEGIN, 10 PHYSICAL. The lbits header is allocated before boot.
    yield (0, 61940, 8, 0, 0, 0, 6747, 176421)
    for i, h in enumerate((179092, 179098, 179112, 179113, 179115)):
        yield (10, 0, 0, 0, 0, 61910, 6917 if i == 0 else 6918, h)
    for h in range(179117, 179242, 2):
        yield (10, 76246, 8, 1, 1 << 24, 61910, 6918, h)
    for h in (179244, 179250):
        yield (10, 76246, 8, 1, 1 << 24, 61910, 6927, h)
    # UPDATE, RELEASE, CLAIM, PUBLISH and END occur between the same guards.
    yield (5, 61940, 8, 0, 0, 1, 6932, 179253)
    yield (6, 61940, 8, 0, 0, 16, 6932, 179253)
    yield (7, 76253, 16, 0, 0, 8, 6932, 179253)
    yield (8, 76253, 16, 1, 1, 0, 6932, 179253)
    yield (9, 76253, 16, 1, 1, 0, 6932, 179253)


def instruction(opening):
    check(sha256(opening).hexdigest() == OPENING, "different opening")
    pc, = unpack_from("<Q", opening, 16)
    sp, = unpack_from("<Q", opening, 24+31*8)
    word, = unpack_from("<I", opening, 800+4096+96+8+192+pc-0x100174000)
    check((pc, word) == (0x100177628, 0xd10083ff), "different first instruction")
    return (pack("<QIBBBB", pc+4, word, 12, 0, 0, 1) + bytes(range(39, 31, -1)) +
            bytes((3, 2, 1, 0)) + pack("<BQ", 31, sp-32))


def timeline(raw, packet, command):
    check(len(raw) == 76*64 and list(iter_unpack("<8Q", raw)) == list(expected()),
          "different epoch timeline")
    check(packet == command, "wrong instruction or architectural effect")


def validate(output, mutations=False):
    data = read(output/"heap.bin", heap.MAX_HEAP, "bad heap snapshots")
    counters = read(output/"heap-counts.bin", 96, "bad counters")
    report = heap.decode(data, counters, 2)
    check(unpack("<12Q", counters) == (2, 2, 74764, 98, 1117, 73647, 73647, 6964, 179285, 0, 1, 1),
          "different guard or allocation totals")
    live = []
    pos = 0
    for _ in heap.LAYOUTS:
        _, n = unpack_from("<QQ", data, pos)
        pos += 16
        live.append({r[3]: r for r in iter_unpack("<9Q", data[pos:pos+72*n])})
        pos += 72*n
    pre, post = live
    check(pre.keys()-post.keys() == {61940} and post.keys()-pre.keys() == {76246, 76253}
          and pre[61940][:3] == post[76253][:3] == (1319, 3, 1320)
          and pre[61910][:3] == post[61910][:3] == (853, 2, 854)
          and post[76246][:3] == (853, 3, 1432), "wrong watched lifetimes")
    command = instruction(read(output/"opening.bin", 64 << 20, "bad opening"))
    packet = read(output/"instructions.bin", 37, "bad first instruction")
    raw = read(output/"epoch.bin", 76*64, "bad epoch")
    timeline(raw, packet, command)
    report.update(epoch_sha256=sha256(raw).hexdigest(), events=len(raw)//64,
                  instruction_sha256=sha256(packet).hexdigest(),
                  same_address=pre[61940][4] == post[76253][4])
    if mutations:
        rejected = 0
        for blob, width in ((raw, 8), (packet, 1)):
            for i in range(0, len(blob), width):
                changed = bytearray(blob)
                changed[i] ^= 1
                try:
                    timeline(changed, packet, command) if width == 8 else timeline(raw, changed, command)
                except ValueError:
                    rejected += 1
                else:
                    raise ValueError("accepted changed epoch or packet")
        report["rejected"] = rejected
    return report


def capture(build, request, output, gmp=heap.GMP, *, instrument=None):
    data = read(request, 64 << 20, "bad first-step input")
    check(sha256(data).hexdigest() == REQUEST, "different first-step input")
    with TemporaryDirectory(prefix="epoch-probe-") as tmp:
        work = Path(tmp)
        prepare(build, work)
        if instrument is not None:
            instrument(work)
        program = compile_observer(work, gmp)
        output.mkdir(mode=0o700)
        (output/"0").mkdir()
        subprocess.run([program], input=data, cwd=output, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="trusted local step_capture build directory")
    parser.add_argument("--request", type=Path)
    parser.add_argument("--output", required=True, type=Path, help="new run, or existing for replay")
    parser.add_argument("--gmp", type=Path, default=heap.GMP)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    check((args.build is None) == (args.request is None), "supply both --build and --request or neither")
    if args.build is not None:
        capture(args.build, args.request, args.output, args.gmp)
    print(json.dumps(validate(args.output, args.mutations), indent=2))
