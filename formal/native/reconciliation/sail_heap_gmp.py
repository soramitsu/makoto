"""Check the loaded ARM64 GMP resize helper at the cycle-count callback.

The isolated probe uses a trusted local step_capture build. Archive replay
reads data only. It does not load a shared object from the supplied path.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, unpack_from

if __package__:
    from . import sail_heap_epoch as epoch, heap_certificate as cert
else:
    import sail_heap_epoch as epoch
    import heap_certificate as cert

heap, check, read = epoch.heap, epoch.check, epoch.read


def instrument(work):
    src = work/"sail_heap_epoch.c"
    (work/"sail_heap_gmp.h").write_bytes((heap.HERE/"sail_heap_gmp.h").read_bytes())
    data = src.read_text()
    for old, new in (
        ("static void *watched_resize", '#include "sail_heap_gmp.h"\n'
         '__attribute__((noinline)) static void *watched_resize'),
        ("    measure(RELEASE,z__cycle_count,size);",
         "    ensure(__gmp_reallocate_func == watched_resize, \"wrong GMP callback\");\n"
         "    enter_gmp(__builtin_return_address(0),ptr,old,size);\n"
         "    measure(RELEASE,z__cycle_count,size);"),
        ("    limbs_extent(fresh,size);",
         "    callsite[7] = (uintptr_t)fresh;\n    limbs_extent(fresh,size);"),
        ("    observing = false;", "    observing = false;\n    write_gmp();"),
    ):
        check(data.count(old) == 1, "different resize observer")
        data = data.replace(old, new)
    src.write_text(data)


BODY = "9ee9bb05f7d7013a7fd34d48eb96cac481d0c67e6eacb722eb4a14e55ef4e5e8"


def validate(raw, header, old, new):
    check(len(raw) == 96 + 4*36, "different GMP trace size")
    ret, slot, callback, z, ptr, size, request, fresh, base, entry, published, cap = unpack_from("<12Q", raw)
    check(base and base % 4096 == 0 and entry == base+0x129f4 and ret == entry+18*4 and
          slot == base+0x5c0f8 and callback and callback % 4 == 0, "different GMP callback site")
    check(header[:6] == (1319, 0, 0, 1320, z, 16) and old[:6] == (1319, 3, 1320, 61940, ptr, size)
          and new[:6] == (1319, 3, 1320, 76253, fresh, request) and
          (size, request, cap, published) == (8, 16, 2, fresh), "different GMP register allocations")
    check(sha256(raw[96:]).hexdigest() == BODY, "different loaded GMP helper")


def inputs(run, mutations):
    result = epoch.validate(run)
    raw = read(run/"gmp.bin", 240, "invalid GMP callback")
    snapshots = read(run/"heap.bin", heap.MAX_HEAP, "invalid register snapshots")
    coarse = read(run/"epoch.bin", 76*64, "invalid epoch")
    check(sha256(snapshots).hexdigest() == result["heap_sha256"] and
          sha256(coarse).hexdigest() == result["epoch_sha256"], "different epoch inputs")
    before, after = [rows for _, rows in cert.records(snapshots, 2)]
    header, old, new = before[1319], before[1877], after[1878]
    check(header == after[1319], "changed header")
    validate(raw, header, old, new)
    if mutations:
        # Perturb each recorded site or allocation word independently.
        # These edits leave all instruction bytes intact.
        for i in range(12):
            bad = bytearray(raw)
            bad[i*8] ^= 1
            try:
                validate(bad, header, old, new)
            except ValueError:
                continue
            raise ValueError("accepted changed callback word")
        result["rejected_site_words"] = 12
        rejected = 0
        for i in range(96*8, len(raw)*8):
            bad = bytearray(raw)
            bad[i//8] ^= 1 << (i % 8)
            try:
                validate(bad, header, old, new)
            except ValueError:
                rejected += 1
            else:
                raise ValueError("accepted changed GMP helper")
        result["rejected_helper_bits"] = rejected
    result.update(gmp_sha256=sha256(raw).hexdigest(), body_sha256=BODY,
                  scope="selected 22-word GMP resize body, projected frame and returning allocator")
    fields = {"sample": raw, "release": coarse[72*64:73*64], "claim": coarse[73*64:74*64]}
    for name, row in zip(("header", "old", "new"), (header, old, new)):
        fields[name] = pack("<9Q", *row)
    lines = ["namespace NiuePay.HeapGmpData"]
    lines += [f"def {name} : Nat := {hex(int.from_bytes(data, 'little'))}" for name, data in fields.items()]
    lines += ["end NiuePay.HeapGmpData", ""]
    return "\n".join(lines).encode(), result


def qualify(run, output, lean_bin, mutations):
    data, report = inputs(run, mutations)
    sources = {"HeapGmpData": data, "HeapGmp": (heap.HERE/"HeapGmp.lean").read_bytes()}
    prints = {"HeapGmpData": ("HeapGmpData", ""),
              "HeapGmp": ("HeapGmp", "binding execution headerBounds controls")}
    return cert.check_sources(sources, prints, report, output, lean_bin)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="trusted local step_capture build directory")
    parser.add_argument("--request", type=Path)
    parser.add_argument("--gmp", type=Path, default=heap.GMP)
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--run", type=Path, required=True, help="new capture or existing archive")
    parser.add_argument("--output", type=Path, required=True, help="fresh proof directory")
    parser.add_argument("--lean-bin", type=Path, required=True)
    args = parser.parse_args()
    check((args.build is None) == (args.request is None), "supply both --build and --request or neither")
    if args.build is not None:
        epoch.capture(args.build, args.request, args.run, args.gmp, instrument=instrument)
    print(json.dumps(qualify(args.run, args.output, args.lean_bin, args.mutations), indent=2))
