#!/usr/bin/env python3
"""Recreate the patched wrapper proof inputs from an exact C emission."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

import regenerate_sail
import top_variant as v
from top_variant import checked, digest, require

REPORT = "a4f86c4182cbf9f25dea2db3366d624ce68f0f59cc694ff5f5c266b652ac6cfc"


def same(path, content):
    data = content.encode() if isinstance(content, str) else content
    require(path.read_bytes() == data, "changed variant input " + path.name)


def json_eq(path, obj):
    require(json.loads(path.read_bytes()) == json.loads(json.dumps(obj)), "changed " + path.name)


def depth_readers(archive, root, mode):
    """Check the signed readers with exactly the reviewed JSON migration."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    try:
        from core_binding import run_checker
    finally:
        sys.path.pop(0)
    run_checker("reconciliation/wrapper_depth",
                [mode, root/"top_depth.json", archive, root], [])


def prepared(archive, root):
    depth_readers(archive, root, "variant-archive")
    for path in root.iterdir():
        if path.name not in {"top_depth.json", "top_control.py", "top_variant.py"}:
            same(archive/path.name, path.read_bytes())


def verify(packet, archive, model_path):
    report = json.loads(checked(archive/"report.json", REPORT))
    for name, pin in report["files"].items():
        require(not Path(name).is_absolute() and ".." not in Path(name).parts, "archive traversal")
        checked(archive/name, pin)
    code = checked(model_path, v.FIXED)
    index = v.original.c_index(code)
    with TemporaryDirectory(prefix="top-variant-") as name:
        root = Path(name)
        v.prepare(archive, root)
        prepared(archive, root)
        runtime = root/"lib"
        regenerate_sail.stage_library(packet/"inputs/releases/sail-0.19.tbz", runtime)
        for file, pin in v.top_native.NEW_RUNTIME.items():
            checked(runtime/file, pin)
        arm = packet/"inputs/new/arm-v9.4-a"
        s, source_helpers, prelude = v.source_inputs(arm, runtime)
        c, more, signatures = v.c_inputs(code, index, prelude)
        arithmetic, trees, stats = v.recover(s, c, more)
        base = checked(arm/"src/v8_base.sail", v.original.SOURCES["v8_base.sail"]).decode()
        tags = v.top_classes.declarations(base, code, code[index["zUnreachable"]].decode())
        classes = v.top_classes.recover(source_helpers, more, tags)
        storage = v.scratch(code, c, more)
        inputs = {"sail": {**s, **source_helpers}, "c": {**{"z"+k: t for k,t in c.items()}, **more}}
        slices = {}
        for side, bodies in inputs.items():
            slices[side] = {}
            for key, body in bodies.items():
                same(archive/side/(key + "." + side), body)
                slices[side][key] = digest(body.encode())
        json_eq(archive/"bindings.json", {"slices": slices, "statistics": stats, "signatures": signatures,
                                          "scratch": storage, "predicates": v.PREDICATES})
        json_eq(archive/"trees.json", trees)
        json_eq(archive/"arithmetic.json", arithmetic)
        json_eq(archive/"classes.json", {"tags": tags, "classifiers": classes})
        same(archive/"RuntimeEmission.lean", v.render(arithmetic, trees["sail"], trees["c"], classes))
        edits, bad = v.controls(c, more, arithmetic, trees, classes, tags)
        json_eq(archive/"controls.json", edits)
        instrumented = root/"top_model.c"
        patches = v.top_native.render(code, index, signatures, instrumented, repaired=True)
        patches["header"] = v.replace_one((v.HERE/"top_probe.h").read_text(), r"int main\(void\)",
                                          "static int wrapper_probe(void)") + '\n#include "top_variant_probe.h"\n'
        proof = report["proof"]
        native = report["native"]
        require(native["instrumented"] == regenerate_sail.file_sha(instrumented)
                and native["runtime"] == v.top_native.NEW_RUNTIME, "instrumented source")
        saved = json.loads((archive/"instrumentation.json").read_bytes())
        saved.pop("compile")
        require(saved == json.loads(json.dumps(patches)), "changed instrumentation")
    probe, events = v.top_native.witnesses(checked(archive/"native.txt", v.TRACE).decode(), repaired=True)
    probe = probe.replace("import TopDepth", "import TopVariant").replace("inspect corrected ", "inspect patched ")
    bad["BadPayload"] = v.top_native.wrong_payload(probe)
    same(archive/"VariantProbe.lean", probe)
    witness, cases = v.witnesses(checked(archive/"live.txt", v.WIDTH_TRACE).decode())
    same(archive/"LiveProbe.lean", witness)
    for module, claim in bad.items():
        same(archive/(module+".lean"), claim)
    claims = ["NiuePay.TopControl." + x for x in v.CLAIMS + events + cases]
    require(set(proof["axioms"]) == set(claims) and proof["negative"] == list(bad),
            "variant theorem inventory")
    same(archive/"VariantAxioms.lean", "import VariantProbe\nimport LiveProbe\n"
         + "".join("#print axioms " + name + "\n" for name in claims))
    require(report["model"] == v.FIXED and report["compiler_patch"] == v.PATCH
            and len(index) == report["definitions_indexed"] and report["control_edits"] == len(edits),
            "variant provenance")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet", "archive", "model"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    verify(args.packet, args.archive, args.model)
    print("Reconstructed both wrapper trees, width and class helpers, native instrumentation and claims.")


if __name__ == "__main__":
    main()
