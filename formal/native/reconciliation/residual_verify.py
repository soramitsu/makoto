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
else:
    import adaptive_batch as batch
    import adaptive_selector as selector
    import adaptive_verify as av


HERE = Path(__file__).resolve().parent
require = av.require
TOOLS = HERE / "projection"
CATALOG = {group: {name: tuple(info) for name, info in entries}
           for group, entries in json.loads((TOOLS / "catalog.json").read_bytes()).items()}
PRINTS = CATALOG["projection"]
BLOCKS = (TOOLS / "blocks.json").read_bytes()
BATCH_OFFSET = 0x449d0


def render(mode, *inputs):
    return av.arm.run_checker("reconciliation/projection", [mode], inputs)


def batch_bytes(words):
    require(len(words) == 989 and all(type(w) is int and 0 <= w < 2**32 for w in words),
            "expected a 989-word residual kernel")
    return struct.pack("<989I", *words)


def coverage():
    return json.loads(render("coverage", b"", BLOCKS))


def image_source(data, words):
    report, lean = render("image", batch_bytes(words), data).split(b"\n", 1)
    return json.loads(report), lean


def sources(names, generated):
    require(generated.keys() <= names.keys(), "unexpected generated module")
    return {name: generated[name] if name in generated else (HERE / (name + ".lean")).read_bytes()
            for name in names}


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
    result = json.loads(render("project", batch_bytes(words), BLOCKS))
    require(result.pop("coverage") == coverage(), "inconsistent ARM64 projection")
    generated = {k: v.encode() for k, v in result.items()}
    generated["AdaptiveSelectorRelease"] = reduction
    return sources(PRINTS, generated)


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
