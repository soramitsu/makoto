#!/usr/bin/env python3
"""Check reservation proofs against the relink and a trusted lifetime rebuild.

Run projection_verify.py --stage lifetime first to rebuild the prior modules from local sources.
--base must be the trusted rebuild. Retained proof objects are comparison
data only. Both the base directory and the prior archive stay unchanged.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil

if __package__:
    from . import projection_verify as previous, reservation_image, reservation_replay
else:
    import projection_verify as previous
    import reservation_image
    import reservation_replay

base, verify = previous.base, previous.verify
require, encoded = previous.require, previous.encoded
BASE_PROOF = "d0885668dccc868fd301ef63deb73088b1a2a1007053019a1e5d692f55feba13"
# Independent builds with Lean 4.30.0 produced this identical report. It
# covers the new compiled objects, local sources, logs and linked ranges.
ACQUIRE_REPORT = "12695dd04eadc95caa62f1f9233ef2372a59b9f0eea8e5d6344bc6e8d0c10947"
NS = previous.PLAN["projection"]["namespace"] + ".Acquire"
PRINTS = {
    "AcquireAttempt": (NS, "direct evaluated retained"),
    "AcquireCopy": (NS, "matched decoded sources executed untouched copyByte copied"),
    "AcquireDispatch": (NS, "argumentsReady zeroLength unpacks normal requestSize"),
    "AcquireEntry": (NS, "caller capped begun Frame.saves Frame.caller Frame.ledger"),
    "AcquireFailure": (NS, "failed stopped Contract.prior failureState partialState"),
    "AcquireFrame": (NS, "Room.top Room.localFit Room.header Room.output Room.buffer linked Frame.then Frame.init Frame.commit"),
    "AcquireGrow": (NS, "assembled mallocLink arguments sizeBounds product routed grown"),
    "AcquireGrowResult": (NS, "emitted readback spared"),
    "AcquireHeap": (NS, "Contract.space Contract.away Contract.nonnull mirrors"),
    "AcquireImage": (NS + ".Image", "matched frames order branches calls reserveCall"),
    "AcquireImageInit": (NS + ".Image", "schedule stored initialized grid"),
    "AcquireLoop": (NS, "emptyRead splitAt succeeded successPrefix"),
    "AcquireOpening": (NS, "copyCode run Frame.endSaves Frame.outer Frame.bank opening"),
    "AcquireProgram": (NS, "decline occupied retail"),
    "AcquireRestore": (NS, "saved kept bank restored"),
    "AcquireReturn": (NS, "addresses denied refused accepted"),
    "AcquireSlots": (NS, "addr Has.load written miss Has.keep Slot.keep initial fresh Grid.live"),
    "AcquireSuccess": (NS, "noneNeeded allReady ready skipped"),
    "AcquireTypes": (NS, "widths limit"),
    "AcquireUpdate": (NS, "Grid.next Grid.same Grid.empty commitOutside initOutside"),
}


def bind(modules, image):
    """Read the literal lists as data, independently of Lean elaboration."""
    for name, attr, words in (
        ("AcquireImage", "scratchWords", image["scratch"][1]),
        ("AcquireImage", "reserveWords", image["try_reserve_exact"][1]),
        ("AcquireGrow", "finishWords", image["finish_grow"][1]),
        ("AcquireCopy", "copyWords", image["scratch"][1][174:192]),
    ):
        previous.lifetime_image._lean(modules[name].decode(), attr, words)
    for name, attr, key in (
        ("AcquireImage", "scratchBase", "scratch"),
        ("AcquireImage", "reserveBase", "try_reserve_exact"),
        ("AcquireImage", "growBase", "finish_grow"),
        ("AcquireGrow", "finishBase", "finish_grow"),
        ("AcquireGrow", "mallocBase", "_malloc"),
    ):
        expected = f"def {attr} : Nat := {image[key][0]:#x}"
        require(modules[name].decode().splitlines().count(expected) == 1,
                "different linked address " + attr)


def pinned(path):
    """Check the entire lifetime evidence before loading any compiled dependency."""
    files = verify.inventory(path)
    require(sha256(encoded(files)).hexdigest() == BASE_PROOF, "changed lifetime proof inventory")
    return files


def report(lifetime, observed, out):
    before = pinned(lifetime / "proof")
    files = verify.inventory(out)
    modules = base.caller.sources(PRINTS, {})
    extra = {f"{m}.{ext}" for m in modules for ext in ("lean", "olean", "log")}
    require(extra.isdisjoint(before), "inherited proof overwritten")
    require(files.keys() - {"acquire-report.json"} == before.keys() | extra, "proof inventory")
    for name, value in before.items():
        require(files[name] == value, "different inherited proof " + name)
    reports = {}
    for name, src in modules.items():
        require(src == (out / (name + ".lean")).read_bytes(), "different local source " + name)
        reports[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    image = reservation_image.load(observed / "project")
    bind(modules, image)
    observer = reservation_replay.projection(image, (observed / "allocation.json").read_bytes())
    paths = reservation_replay.paths(image)
    code = {name: {"address": start, "words": len(ws),
                   "sha256": sha256(reservation_image.boundary_image._packed(ws)).hexdigest()}
            for name, (start, ws) in image.items()}
    return {"lifetime_report_sha256": before["lifetime-report.json"], "modules": reports,
            "linked": code, "allocation_cases": observer, "reservation": paths}


def check_report(actual, regenerated):
    require(actual == encoded(regenerated), "different acquisition report")
    require(sha256(actual).hexdigest() == ACQUIRE_REPORT, "unqualified acquisition report")


def check(lifetime, observed, out):
    data = report(lifetime, observed, out)
    check_report((out / "acquire-report.json").read_bytes(), data)
    return {"modules": len(data["modules"]),
            "reports": sum(len(r["theorems"]) for r in data["modules"].values()),
            "proof_files": len(verify.inventory(out))}


def build(lifetime, observed, trusted, out, lean_bin, jobs):
    previous.separate_rebuild(lifetime, trusted)
    previous.separate_rebuild(lifetime, out)
    require(not out.exists() and not out.resolve().is_relative_to(trusted.resolve()),
            "choose a new output outside the base")
    pinned(lifetime / "proof")
    pinned(trusted)
    shutil.copytree(trusted, out)
    pinned(out)
    modules = base.caller.sources(PRINTS, {})
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    data = report(lifetime, observed, out)
    (out / "acquire-report.json").write_bytes(encoded(data))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("lifetime", "observed", "base", "output", "lean-bin"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--jobs", type=int, choices=range(1, 17), default=3)
    args = p.parse_args()
    build(args.lifetime, args.observed, args.base, args.output, args.lean_bin, args.jobs)
    print(json.dumps(check(args.lifetime, args.observed, args.output), sort_keys=True))
