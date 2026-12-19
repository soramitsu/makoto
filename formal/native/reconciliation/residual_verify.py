#!/usr/bin/env python3
"""Compose the projected ARM64 cuts with the released residual Core in Lean.

Regenerate the Core terms, selector reduction and each instruction block
in one fresh directory. Never import an archived olean or run the image.
The caller, full register and stack checks, RUP replay and relinking are
separate checks in payment_verify.py --residual.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

if __package__:
    from . import adaptive_batch as batch, adaptive_selector as selector, adaptive_verify as av
    from . import residual_entry, residual_regular, residual_checked
else:
    import adaptive_batch as batch
    import adaptive_selector as selector
    import adaptive_verify as av
    import residual_entry
    import residual_regular
    import residual_checked


HERE = Path(__file__).resolve().parent
require = av.require
FRAME = {"keep": (0, 1), "saves": (24, 36), "pointers": (39, 47),
         "restore": (976, 988), "ret": (988, 989)}
MIXED = {
    "conservation": (805, 811), "known": (811, 814), "validate": (814, 836),
    "accumulate": (836, 853), "success": (853, 878), "invalid": (892, 894),
    "unknown": (904, 906), "reason": (906, 908), "failure": (908, 930),
    "stores": (972, 976),
}
PRINTS = {
    "AdaptiveSelectorTree": selector.PRINTS["AdaptiveSelectorTree"],
    "AdaptiveSelectorRelease": selector.PRINTS["AdaptiveSelectorRelease"],
    "ResidualCode": ("A64.Residual", ""),
    "ResidualMachine": ("A64.Residual", "cbByte cbWidths"),
    "ResidualProof": ("A64.Residual", "lifted"),
    "ResidualAgreement": ("A64.Residual", "mixedRow"),
    "ResidualFrameCode": ("A64.Residual.Frame", ""),
    "ResidualFrame": ("A64.Residual.Frame", "setup columns restored frameless"),
    **residual_entry.PRINTS,
    **residual_regular.PRINTS,
    **residual_checked.PRINTS,
    "ResidualLinked": ("A64.Residual", "equations selection agreement batch chunks retry"),
    "ResidualBytes": ("A64.Residual.Bytes", "location littleEndian exactRow sample stable batchFromBytes"),
}


def coverage():
    """Account for shared exits once and keep address/ABI-only words separate."""
    def pcs(parts):
        return {i for a, b in parts for i in range(a, b)}

    blocks = {"entry": residual_entry.BLOCKS, "regular": residual_regular.BLOCKS.values(),
              "mixed": MIXED.values(), "checked": residual_checked.RUNS}
    scalar = set().union(*(pcs(v) for v in blocks.values()))
    sample = set(range(171, 749))
    other = pcs(FRAME.values()) - scalar
    require(other == pcs(residual_entry.OPAQUE) - sample, "inconsistent frame blocks")
    require(not (scalar & (sample | other)) and scalar | sample | other == set(range(989)),
            "incomplete or overlapping ARM64 projection")
    return {"scalar": len(scalar), "sample": len(sample), "pointer_frame_and_abi": len(other),
            "scalar_block_words_including_sharing": {k: len(pcs(v)) for k, v in blocks.items()}}


def literals(words, blocks, namespace):
    lines = ["import AdaptiveInduction", "namespace " + namespace]
    for name, (start, stop) in blocks.items():
        body = ", ".join(hex(w) for w in words[start:stop])
        lines.append(f"def {name} : List Nat := [{body}]")
    lines.append("end " + namespace)
    return ("\n".join(lines) + "\n").encode()


def projection(machine, image, *, schedule="residual"):
    raw = av.arm.linked(image)
    digest = sha256(raw).hexdigest()
    name = schedule
    build, expected = {"residual": (av.residual.BUILD, av.caller.RESIDUAL),
                       "leading": (av.leading.BUILD, av.caller.LEADING),
                       "collected": (av.collected.BUILD, av.caller.COLLECTED)}[name]
    require(digest == build.batch == expected, "different ARM64 batch")
    words = struct.unpack("<989I", raw)
    root = machine / name
    release = av.release(root, name)
    artifact = (root / "package/target/release" / av.source.PACKAGE).read_bytes()
    require(av.source.digest("artifact", artifact) == release["artifact"], "changed program")
    core = json.loads(artifact)
    tree = selector.project(words)
    controls = dict(selector.source_controls(core["fns"][22]))
    generated = selector.driver(selector.reify(core), tree, controls)
    result = {"variant": name, "batch": digest, "ofuda": release["ofuda"], "coverage": coverage(),
              "selector_tree": sha256(tree.encode()).hexdigest(),
              "selector_core_edits": list(controls), "selector_word_edits": selector.machine_controls(words)}
    return words, generated.encode(), result


def modules(words, reduction):
    dynamic = {"AdaptiveSelectorRelease": reduction,
               "ResidualCode": literals(words, MIXED, "NiuePay.A64.Residual"),
               "ResidualFrameCode": literals(words, FRAME, "NiuePay.A64.Residual.Frame")}
    for part in (residual_entry, residual_regular, residual_checked):
        sources = part.modules(words)
        require(set(sources) == set(part.PRINTS) and not dynamic.keys() & sources.keys(),
                "inconsistent module inventory")
        dynamic.update(sources)
    return {name: dynamic[name] if name in dynamic else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}


def prove(sources, out, lean_bin, *, prints=PRINTS):
    """Run Lean and leanchecker on the new modules beside their fresh dependencies."""
    for name, data in sources.items():
        with (out / (name + ".lean")).open("xb") as f:
            f.write(data)
    result = av.verify.prove(sources, {}, out.resolve(), lean_bin.resolve())
    checks = {}
    for name, data in sources.items():
        require((out / (name + ".lean")).read_bytes() == data, "proof source changed")
        checks[name] = {"sha256": sha256(data).hexdigest(),
                        "theorems": selector.count_verify.checked(name, out, prints=prints)}
    return result["lean"], checks


def report(out, prev, inputs, checks):
    require(list(checks) == list(PRINTS), "missing proof modules")
    require(prev["releases"][inputs["variant"]]["ofuda"] == inputs["ofuda"], "source mismatch")
    result = {**inputs, "lean": prev["lean"], "modules": checks,
              "batch_audit": av.mixes.digest(out / "adaptive-batch.json"),
              "total_modules": prev["total_modules"] + len(checks),
              "total_reports": prev["total_reports"] + sum(len(c["theorems"]) for c in checks.values()),
              "scope": "projected ARM64 to typed Core, byte-backed inputs and bounded chunks",
              "outside": ["Mach-O and Core extraction, specialization of the instruction semantics",
                          "live-register projection, inter-block frame correspondence, packed lane selection",
                          "valid descriptors and byte backing, aligned private stack, disjoint writes",
                          "compiler replay, relinking and full path certificates in payment_verify.py"]}
    (out / "residual.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    return result


def build(machine, archive, image, out, lean_bin, *, schedule="residual"):
    words, reduction, inputs = projection(machine, image, schedule=schedule)
    sources = modules(words, reduction)
    prev = batch.build(machine, archive, out, lean_bin, schedule=schedule)
    lean, checks = prove(sources, out, lean_bin)
    require(lean == prev["lean"], "Lean changed during verification")
    return report(out, prev, inputs, checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("machine", "archive", "image", "output", "lean-bin"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    result = build(args.machine, args.archive, args.image, args.output, args.lean_bin)
    print("Linked batch", result["batch"])
    print("Checked modules", result["total_modules"], "dependency reports", result["total_reports"])
    print("Projection and assumptions in", args.output / "residual.json")


if __name__ == "__main__":
    main()
