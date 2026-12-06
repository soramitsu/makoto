"""Compose byte-memory and register effects through returns in the linked image."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release import store_effects, store_writeback


def run(image, registers, pairs, frames, guard, out):
    regs, pair, frame, guard, out = (p.resolve() for p in (registers, pairs, frames, guard, out))
    out.mkdir(parents=True, exist_ok=True)
    paths = [out, frame, pair, regs, guard]
    reports = [regs/"link-register.json", pair/"link-pairs.json", frame/"call-frames.json"]
    records = [json.loads(p.read_bytes()) for p in reports]
    require(all(r["image_sha256"] == sha(image.data) for r in records), "mixed physical return inputs")
    require(records[2]["register_proof"] == sha(reports[0].read_bytes()), "different certified frame table")
    require((pair/"GuardModel.lean").read_bytes().rstrip(b"\n") == (guard/"GuardModel.lean").read_bytes().rstrip(b"\n"),
            "stack memory checkers use different word interpretations")
    models = {"LinkSlotMemory": "link_slot_memory.lean.inc", "StoreEffects": "store_effects.lean.inc",
              "PhysicalReturns": "physical_returns.lean.inc"}
    digests = {name: compile_module(out, name, (HERE / f).read_text(), paths) for name, f in models.items()}
    stores = store_effects.check(image, out, paths)
    writebacks = store_writeback.check(out, paths, len(records[0]["routines"]))
    result = dict(image_sha256=sha(image.data), modules=digests, store_operands=stores, store_writebacks=writebacks, inputs={f.name:sha(f.read_bytes()) for f in reports},
                  entries=len(records[0]["routines"]), returns=records[0]["counts"]["returns"],
                  calls=records[2]["direct_calls"], tails=records[2]["tail_calls"],
                  property="observed updates of physical register and byte memory preserve each linked continuation",
                  domain="normal execution, nonwrapping frame addresses, stores and ABI calls respecting the live eight-byte spill footprint")
    write_json(out/"physical-returns.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image","registers","pairs","frames","guard","out"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    print(run(Image(a.image), a.registers, a.pairs, a.frames, a.guard, a.out))
