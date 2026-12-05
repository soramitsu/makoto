"""Check that missing or misbound site proofs cannot qualify a release library."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import Image, require
from norito import sha, write_json
from flow import PIN
from release.acyclic_progress import compile_module
from release.composition import collect, index_replays, inventory
from release.composition_guards import check_rows


def check(archive, index=None, imagefile=None, corefile=None):
    sources = {
        "readers": "containers/reader-domains/domains.json", "fixtures": "fixtures/domains.json",
        "frame_fixtures": "frame-fixtures/fixture-domains.json", "sha": "sha/composition.json",
        "crc": "crc/domains.json", "guards": "guards/guards.json", "forward": "forward/domains.json",
        "frame": "frame/domains.json", "literal": "literal/domains.json", "text": "text/text-imports.json",
        "text_fixtures": "text-fixtures/domains.json", "memory": "memory/memory-domains.json",
        "sha_final": "sha-final/domains.json", "probes": "probes/probes.json",
    }
    imagefile = imagefile or archive / "build/library.dylib"
    corefile = corefile or archive / "build/library.core.json"
    sources.update(bounds="bounds/bounds.json", sha_loops="sha-loops/loop-progress.json")
    if index:
        refs = json.loads(index.read_bytes())
        def absolute(ref):
            absolute_ref = {**ref, "file": str((index.parent / ref["file"]).resolve())}
            if "repositories" in ref:
                absolute_ref["repositories"] = {k: str((index.parent / p).resolve()) for k,p in ref["repositories"].items()}
            return absolute_ref
        refs = {k: {name: absolute(item) for name, item in v.items()} if k in ("source", "protected_guards")
                else absolute(v) for k, v in refs.items()}
    else:
        def ref(path):
            return {"file": str(path.resolve()), "sha256": sha(path.read_bytes())}
        refs = {k: ref(archive / p) for k, p in sources.items()}
        refs["source"] = {"core": ref(archive / "source/norito.core"), "ofuda": ref(archive / "source/norito.ofuda"),
                          "replay": ref(archive / "source-replay.log")}
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    original = {name: json.loads(Path(refs[name]["file"]).read_bytes()) for name in sources}
    collect(image, core, original)
    def reject(label, modify, message):
        candidate = deepcopy(original)
        modify(candidate)
        try:
            collect(image, core, candidate)
        except ValueError as error:
            require(message in str(error), f"{label} encountered an unrelated failure: {error}")
        else:
            raise ValueError(f"{label} was incorrectly accepted")

    reject("missing internal proof", lambda p: p["forward"]["sites"].pop(), "no call-site proof")
    reject("missing import proof", lambda p: p["memory"]["sites"].pop(), "no call-site proof")
    reject("missing indirect probe", lambda p: p["probes"]["sites"].pop(), "incomplete Darwin")
    reject("changed callee", lambda p: p["text"]["internal_sites"][0].update(callee="another"), "on callee")
    reject("changed caller", lambda p: p["frame"]["sites"][0].update(caller="another"), "on caller")
    reject("changed target", lambda p: p["text_fixtures"]["memory_sites"][0].update(target=0), "on target")
    reject("inconsistent reachability", lambda p: p["forward"]["sites"].append(
        dict(p["forward"]["sites"][0], outcome="unreachable")), "inconsistent reachability")
    # The index consumer must bind both the recorded results and this machine image.
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        manifest = folder / "checks.json"
        def rejected(refs, core, reason):
            write_json(manifest, refs)
            try:
                index_replays(imagefile, core, manifest, folder)
            except ValueError as error:
                require(reason in str(error), f"unexpected manifest rejection: {error}")
            else:
                raise ValueError("unsound call-site manifest was accepted")
        rejected({k: v for k, v in refs.items() if k != "sha"}, corefile, "incomplete")
        rejected(refs | {"sha": refs["sha"] | {"sha256": "0" * 64}}, corefile, "report changed")
        swapped = folder / "other-report.json"
        write_json(swapped, original["guards"] | {"image_sha256": "0" * 64})
        rejected(refs | {"guards": {"file": str(swapped), "sha256": sha(swapped.read_bytes())}},
                 corefile, "mixed proof images")
        changed = folder / "other-core.json"
        write_json(changed, core | {"mutation": True})
        rejected(refs, changed, "unreviewed Core table")
        altered = deepcopy(core)
        function = next(f for f in altered["fns"] if f["requires"])
        function["requires"].pop()
        write_json(changed, altered)
        rejected(refs, changed, "changed executable Core or contract: fns")
        source = refs["source"]
        swapped_ofuda = folder / "swapped-ofuda.json"
        certificate = json.loads(Path(source["ofuda"]["file"]).read_bytes())
        write_json(swapped_ofuda, certificate | {"core": "sha256:" + "0" * 64})
        rejected(refs | {"source": source | {"ofuda": {"file": str(swapped_ofuda),
                                                       "sha256": sha(swapped_ofuda.read_bytes())}}},
                 corefile, "signed Core differs")
        replay = folder / "swapped-verifier.jsonl"
        replay.write_text(json.dumps({"kind":"verify","outcome":"accepted","ofuda":"wrong","artifact":"wrong"}))
        rejected(refs | {"source": source | {"replay": {"file": str(replay), "sha256": sha(replay.read_bytes())}}},
                 corefile, "independent verifier did not accept")
        if "revision_receipt" in source:
            swapped_qualification = folder / "swapped-qualification.json"
            original_qualification = source["revision_receipt"]
            changed_qualification = json.loads(Path(original_qualification["file"]).read_bytes())
            changed_qualification["pins"]["norito"]["sha256"] = "0" * 64
            write_json(swapped_qualification, changed_qualification)
            rejected(refs | {"source": source | {"revision_receipt": original_qualification
                                      | {"file":str(swapped_qualification), "sha256":sha(swapped_qualification.read_bytes())}}},
                     corefile, "pinned Git source snapshot changed")
        if "protected_guards" in refs:
            protection = refs["protected_guards"]
            paths = {k: Path(r["file"]) for k, r in protection.items()}
            reports = {k: json.loads(p.read_bytes()) for k, p in paths.items()}
            folders = {k: p.parent for k, p in paths.items()}
            names, _, external, _ = inventory(image, core)
            failures = {pc:r for pc,r in external.items() if r["callee"] == "___stack_chk_fail"}
            def reject_guard(altered, reason):
                try:
                    check_rows(image, core, original["guards"], names, failures, altered,
                               folders, protection["normal"]["sha256"])
                except ValueError as error:
                    require(reason in str(error), f"unexpected guard rejection: {error}")
                else:
                    raise ValueError("misbound protected guard was accepted")
            altered = deepcopy(reports)
            entries = altered["body"]["entries"]
            entries[0]["failure"], entries[1]["failure"] = entries[1]["failure"], entries[0]["failure"]
            reject_guard(altered, "failure PC differs")
            altered = deepcopy(reports)
            del altered["typed"]["entries"][reports["reload"]["entries"][0]["name"]]
            reject_guard(altered, "incomplete typed")
            altered = deepcopy(reports)
            altered["typed"]["linked_guard_proof_sha256"] = "0" * 64
            reject_guard(altered, "disjoint")
            # Keep the imported compiled code and models fixed. A substituted BL word must
            # make the actual kernel calculation fail at the fatalCalls theorem.
            source = (index.parent / "protected-guards/GuardFailureCalls.lean").read_text()
            rows = json.loads((index.parent / "protected-guards/failure-sites.json").read_bytes())
            first = rows[0]
            old = f"({first['failure_pc']}, {first['failure_word']})"
            require(source.count(old) == 1, "expected one BL operand in exact failure table")
            source = source.replace(old, f"({first['failure_pc']}, {0xd503201f})")
            deps = [folder, folders["linked"], folders["flow"], folders["reload"],
                    Path(refs["bounds"]["file"]).parent, PIN / ".lake/build/lib/lean"]
            try:
                compile_module(folder, "WrongGuardFailureWord", source, deps)
            except ValueError as error:
                require("decide" in str(error) and "false" in str(error),
                        f"unexpected kernel mutation rejection: {error}")
            else:
                raise ValueError("kernel accepted a substituted failure word")
    print("Rejected seven call-site substitutions and seven invalid domain or source manifests")
    if "revision_receipt" in refs["source"]:
        print("Rejected a substituted signed Git package snapshot")
    if "protected_guards" in refs:
        print("Rejected a swapped failure PC, missing typed guard, stale linked proof and substituted BL word")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?")
    parser.add_argument("--index-replays", type=Path)
    parser.add_argument("--image", type=Path)
    parser.add_argument("--core", type=Path)
    a = parser.parse_args()
    if not (a.archive or a.index_replays and a.image and a.core):
        parser.error("provide either a cold-proof archive or --index-replays, --image and --core")
    check(a.archive, a.index_replays, a.image, a.core)
