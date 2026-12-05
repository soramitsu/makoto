"""Recheck the loadable prepared-Text theorem with kernel proofs of its word operations."""
import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.header_writer import sat_module
from release import kernel_frame_word, kernel_header_word
from release.module_identity import assert_objects, closure
from release.string_results import archived
from saniwa.crc_read_a2 import IMAGE, CORE, OFUDA, canonical

# All original module source and object identities, including the machine projections.
INPUTS = "1138788db1036b7b23bbaab55c7724a5424e48b6cf760481bff774cc2db32e05"
ENDPOINT = "Norito.Release.PreparedCrcMachine.fromInput"
TARGETS = {
    "FrameWordRange": "FrameWordRange.normal",
    "HeaderStoreWordBits": "HeaderStoreWordBits.assembled",
    "HeaderWordStore": "HeaderWordStore.normal",
    "NativeOffset": "Norito.Release.FramePrimitives.offsetCorrect",
    "Utf8FullWord": "Norito.Release.Utf8Pack.full",
}


def axioms(log, theorem):
    item = re.search("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    require(item is not None, "missing axiom inventory for " + theorem)
    return {name.strip() for name in item[1].split(",") if name.strip()}


def rebuild(image, proof, stage):
    baseline, root = archived(proof)
    support = PIN / ".lake/build/lib/lean"
    roots = [root, root / "imports", support]
    require(sha(image.read_bytes()) == baseline["image_sha256"] == IMAGE and
            baseline["signed"]["signed_core_sha256"] == CORE and baseline["signed"]["ofuda"] == OFUDA,
            "the proof does not match this signed Norito image")
    objects = closure([root / "PreparedCrcMachine.olean"], roots, artifact_roots=roots)
    assert_objects(baseline["compiled_modules"], objects)
    require(sha(canonical(objects)) == INPUTS, "the baseline proof module closure differs")

    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    graph, sources, paths = {}, {}, {}
    for name in objects:
        rel = Path(*name.split("."))
        folder = next(r for r in roots if (r / rel.with_suffix(".olean")).is_file())
        paths[(folder / rel.with_suffix(".olean")).resolve()] = name
        sources[name] = ((PIN if folder == support else folder) / rel.with_suffix(".lean"))
    for name, source in sources.items():
        imports = subprocess.check_output(["lean", "--deps", source], cwd=PIN, env=env, text=True)
        graph[name] = {paths[p] for line in imports.splitlines() if (p := Path(line).resolve()) in paths}

    # Re-elaborate every transitive importer. Unaffected proofs come from the authenticated closure.
    changed = set(TARGETS)
    refutations = {}
    for name in TopologicalSorter(graph).static_order():
        if changed.isdisjoint(graph[name]) and name not in changed:
            continue
        changed.add(name)
        original = sources[name].read_text()
        if name == "HeaderWordStore":
            source = kernel_header_word.replacement_source(original)
        elif name == "FrameWordRange":
            source = kernel_frame_word.replacement_source(original)
        elif name in TARGETS:
            templates = {"HeaderStoreWordBits": "header_collect_kernel.lean.inc",
                         "NativeOffset": "native_offset_kernel.lean.inc", "Utf8FullWord": "utf8_fullword_kernel.lean.inc"}
            term = (HERE / templates[name]).read_text()
            module = "namespace " + name + ".Audit"
            require(original.count(module) == 1, "unrecognized audited component")
            theorem = TARGETS[name].split(".")[-1]
            def signature(text):
                return " ".join(text.split("theorem " + theorem + " (", 1)[1].split(":= by", 1)[0].split())
            require(signature(original) == signature(term), "the public theorem changed")
            audit = original.split(module, 1)[1]
            old = "checkCoreAxioms `" + TARGETS[name] + " true"
            require(audit.count(old) == 1, "missing original axiom audit")
            source = term + "\n" + module + audit.replace(old, old.removesuffix("true") + "false")
        else:
            source = original
        if name in {"WrittenPadded", "WrittenPlain"}:
            # These two dependent modules use bv_decide on lifted stores. Independently
            # replay the numbered clauses and hints before importing their replacement objects.
            certs = stage / "refutations" / name
            refutations[name] = sat_module(certs, name, source, [stage, *roots])
            for ext in (".lean", ".olean"):
                shutil.copyfile(certs / (name + ext), stage / (name + ext))
        else:
            require("  bv_decide " not in source, "unhandled reflected obligation in " + name)
            compile_module(stage, name, source, [stage, *roots])
    require("PreparedCrcMachine" in changed, "no rebuilt endpoint")
    after = closure([stage / "PreparedCrcMachine.olean"], [stage, *roots], artifact_roots=[stage, *roots])
    require(objects.keys() == after.keys(), "rebuilt endpoint uses different dependencies")
    for name in objects.keys() - TARGETS.keys():
        require(objects[name]["source_sha256"] == after[name]["source_sha256"], "changed dependent source")
        if name not in changed:
            require(objects[name] == after[name], "substituted dependency")

    # Ask Lean for both inventories afresh. Neither a historical log nor a matching count
    # alone establishes the new theorem's dependencies.
    inspect = "import PreparedCrcMachine\n#print axioms " + ENDPOINT + "\n"
    for name, search in (("Before", roots), ("After", [stage, *roots])):
        audit = stage / name
        audit.mkdir()
        compile_module(audit, "Inspect", inspect, [audit, *search])
    before, current = [axioms((stage / name / "Inspect-axioms.log").read_text(), ENDPOINT)
                       for name in ("Before", "After")]
    ordinary = {"propext", "Classical.choice", "Quot.sound"}
    removed = before - current
    for theorem in TARGETS.values():
        require(len([a for a in removed if a.startswith(theorem + "._native.bv_decide.ax_")]) == 1,
                "the replacement did not discharge " + theorem)
    require(current <= before and len(removed) == len(TARGETS) and ordinary <= current,
            "unexpected change in endpoint assumptions")
    return dict(theorem=ENDPOINT, image_sha256=IMAGE, signed=baseline["signed"],
                original_closure=INPUTS, compiled_modules=after, rebuilt_modules=sorted(changed),
                proof_directory=stage.name, replaced=TARGETS, checked_refutations=refutations, removed_axioms=sorted(removed),
                remaining_reflections=sorted(current - ordinary), standard_axioms=sorted(current & ordinary))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("image", "proof", "out"):
        parser.add_argument("--" + arg, required=True, type=lambda v: Path(v).resolve())
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="proofs-", dir=args.out))
    result = rebuild(args.image, args.proof, stage)
    write_json(stage / "kernel-words.json", result)
    write_json(args.out / "kernel-words.json", result)
    print(len(result["removed_axioms"]), "reflected assertions eliminated from", result["theorem"])
