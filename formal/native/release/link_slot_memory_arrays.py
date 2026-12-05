"""Check the reader and writer's indirect stores against their native loop traces and output loans."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import words
from macho import Image, require
from norito import sha, write_json
from release import array_read_progress, array_write_progress
from release.acyclic_progress import compile_module
from release.array_write_trace import Row
from release.link_slot_memory import proposed_kind


class StoreRow(Row):
    """Retain the instruction that produced each symbolically evaluated output address."""

    def __init__(self, ins, layout, name):
        super().__init__(ins, layout, name)
        self.stores = []

    def step(self):
        pc = self.pc
        before = len(self.events)
        super().step()
        self.stores.extend((pc, off.term) for kind, off, _ in self.events[before:] if kind == "store")


def write_terms(ins):
    branches = []
    live = set()
    for layout, label in enumerate(array_write_progress.LAYOUTS):
        short = StoreRow(ins, layout, "last").collect()
        more = StoreRow(ins, layout, "more").collect()
        require(short.stores == more.stores, "last writer iteration changed its memory operands")
        for arm in ("start", "capacity", "empty", "begin"):
            require(not StoreRow(ins, layout, arm).collect().stores, "unexpected indirect write at entry")
        terms = ", ".join(f"({i}, {off})" for i, off in short.stores)
        branches.append(f"  | .item .{label} _, p => [{terms}]")
        live.update(pc for pc, _ in short.stores)
    return "def writerStores : Arm → Nat → List (Nat × Nat)\n" + "\n".join(branches) + "\n  | _, _ => []", live


def run(image, corepath, out):
    raw = corepath.read_bytes()
    core = json.loads(raw)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    modules = [
        ("Flow", HERE.parent / "Flow.lean"),
        ("GuardModel", HERE / "guards.lean.inc"),
        ("LinkRegister", HERE / "link_register.lean.inc"),
        ("LinkSlotMemory", HERE / "link_slot_memory.lean.inc"),
        ("SlotArguments", HERE / "link_slot_memory_arguments.lean.inc"),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        read = pool.submit(array_read_progress.run, image, core, out)
        write = pool.submit(array_write_progress.run, image, core, out)
        for name, file in modules:
            prefix = "import Flow\n" if name == "GuardModel" else ""
            compile_module(out, name, prefix + file.read_text(), [out])
        read, write = read.result(), write.result()
    return certify(image, core, raw, out, read, write)


def certify(image, core, raw, out, read, write):
    by_name = {
        "::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (start, words(data))
        for i, (start, data) in image.core_entries(core).items()
    }
    reader = by_name["payload::read_array"]
    writer = by_name["payload::write_array"]
    terms, writer_live = write_terms(writer[1])
    # Redirect Compact's header byte to X8, its capacity. The instruction remains an indexed
    # one-byte store. The symbolic operand check must reject the resulting one-past-end write.
    bad = writer[1].copy()
    bad[41] = (bad[41] & ~(31 << 16)) | (8 << 16)
    try:
        StoreRow(bad, 1, "more").collect()
    except ValueError as failed:
        require(str(failed) == "incorrect register or buffer offset", "unrelated writer mutation failure")
    else:
        raise ValueError("Compact one-past-end mutation accepted")
    report = {}
    text = (HERE / "link_slot_memory_arrays.lean.inc").read_text().replace("-- WRITER_STORES", terms)
    for side, (base, ins), live, progress in [("reader", reader, {63}, read), ("writer", writer, writer_live, write)]:
        static = {pc for pc, word in enumerate(ins) if proposed_kind(word) == "indirect"}
        require(live <= static and progress["pc"] == base, "store inventory disagrees with progress proof")
        require(progress["image_sha256"] == sha(image.data), "progress proof came from another image")
        require(progress["machine_sha256"] == sha(image.read(base, 4 * len(ins))), "array body changed")
        dead = static - live
        for tag, items in [("STATIC", static), ("LIVE", live), ("DEAD", dead)]:
            text = text.replace(f"{side.upper()}_{tag}", str(sorted(items)))
        report[progress["entry"]] = dict(
            start=base,
            indirect_store_pcs=sorted(base + 4 * i for i in static),
            reached_stores=sorted(base + 4 * i for i in live),
            source_unreachable_stores=sorted(base + 4 * i for i in dead),
            machine_sha256=progress["machine_sha256"],
            progress_proof_sha256=progress["proof_sha256"],
        )
    text = text.replace("MUTATED_WRITER", hex(bad[41]))
    proof = compile_module(out, "ArrayStoreWindows", text, [out])
    result = dict(
        image_sha256=sha(image.data),
        core_sha256=sha(raw),
        entries=report,
        proof_sha256=proof,
        olean_sha256=sha((out / "ArrayStoreWindows.olean").read_bytes()),
        theorems=["ArrayStoreWindows.writerSaved", "ArrayStoreWindows.readerSaved"],
        mutations={
            name: dict(pc=base + 4 * i, original=ins[i], replacement=replacement)
            for name, (base, ins), i, replacement in [
                ("compact_capacity_index", writer, 41, bad[41]),
                ("reader_no_increment", reader, 63, 0x390001ae),
                ("reader_wrong_base", reader, 63, 0x380015ce),
            ]
        },
        domain="All typed layouts, arbitrary u64 cursors, capacities, counts and input bytes, "
               "with mapped nonwrapping ABI slice storage disjoint from the saved return word.",
    )
    write_json(out / "link-slot-arrays.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    print(run(Image(args.image), args.core, args.out)["entries"])
