"""Authenticate the assurance evidence without running archived code.

The packet embeds the previous one and the original text of every file that has
changed since. The previous verifier runs in a copy of the tree with those
originals put back. The new checks then run on the current tree. The ledger
check builds its native reader with Kamotsu. Lean and solvers are unnecessary.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import dispatch_archive as dispatch
import semantics_packet as parent
from operand_proofs import check, digest, read

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SEMANTICS = "32d23a58ebcf82995acb985fda28e26df4d7fe89ac83122812448462015e6a7b"
PINS = json.loads(read(HERE/"assurance_pins.json", 1 << 20))
PREVIOUS = 1548
# The checkout that the source list of a packet describes.
REVISION = "7013f4fc"
STORE = "lake env bash audit/NativeProof/kvstore_controls.sh --lean"
# The sealed audit logs predate the Makoto drivers. Only these exact command
# lines have a different spelling in today's stage lists.
ARCHIVED_COMMAND = {
    "bash audit/NativeProof/lowering.sh worklist_table":
        "python3 -B audit/NativeProof/worklist_table.py",
    "bash audit/NativeProof/direct_constructor_refusal.sh":
        "python3 -B audit/NativeProof/direct_constructor_refusal.py",
    "bash audit/NativeProof/splice_selection.sh --mutations":
        "python3 -B audit/NativeProof/splice_selection.py --mutations",
    "lake env bash audit/NativeProof/direct_formula.sh --mutations":
        "lake env python3 -B audit/NativeProof/direct_formula.py --mutations",
    "lake env bash audit/NativeProof/mixed_declarations.sh --mutations":
        "lake env python3 -B audit/NativeProof/mixed_declarations.py --mutations",
    "bash audit/NativeProof/direct_constructor_refusal.sh --mutations":
        "python3 -B audit/NativeProof/direct_constructor_refusal.py --mutations",
    "bash audit/NativeProof/canonical_strings.sh --mutations":
        "python3 -B audit/NativeProof/canonical_strings.py --mutations",
}
ARCHIVED_COMMAND.update({
    f"bash audit/NativeProof/observer.sh {name}{option}":
        f"python3 -B audit/NativeProof/{name}.py{option}"
    for name, option in (("affine_atom", ""), ("prefix_source", ""), ("scalar_dag", ""),
                         ("boolean_traversal", " --mutations"), ("direct_let", " --mutations"))
})
ARCHIVED_COMMAND.update({
    f"lake env bash audit/NativeProof/observer.sh {name}{option}":
        f"lake env python3 -B audit/NativeProof/{name}.py{option}"
    for name, option in (
        ("affine_atom", " --cases"), ("mixed_integer", ""),
        ("mixed_compare", " --mutations --cases"), ("mixed_scalar_cases", ""),
        ("mixed_visit_limits", ""), ("scoped_visits", " --mutations"),
        ("mixed_partial_cases", ""), ("sparse_goal", " --mutations"), ("pruned_receipt", ""),
    )
})
ARCHIVED_COMMAND.update({
    f"bash audit/NativeProof/lowering.sh {name}{option}":
        f"python3 -B audit/NativeProof/{name}.py{option}"
    for name in ("initial_case", "storage_columns", "translate_roots", "direct_equality",
                 "binder_read", "pointwise_store", "pointwise_ids", "pointwise_copy",
                 "countdown_measure", "direct_sequence", "record_calls", "branch_goals",
                 "loop_goals", "structural_intern", "goal_inventory", "binder_scope",
                 "context_rules", "runtime_measure", "list_bounds", "descent_goal",
                 "radix_binders", "context_implications", "scheduler",
                 "range_rules", "radix_rules", "radix_codec_rules", "source_assumptions", "recursive_descent")
    for option in ("", " --mutations")
})
ARCHIVED_COMMAND.update({
    f"bash audit/NativeProof/lowering.sh {name} --mutations":
        f"python3 -B audit/NativeProof/{name}.py --mutations"
    for name in ("scoped_render", "vector_slice", "field_slice", "intern_cases",
                 "goal_connectives", "well_formed_types", "statement_frame", "statement_carriers")
})
ARCHIVED_COMMAND.update({
    f"bash audit/NativeProof/lowering.sh guarded_sum{option}":
        f"python3 -B audit/NativeProof/guarded_sum.py{option}"
    for option in ("", " --declaration --mutations")
})
ARCHIVED_COMMAND.update({
    f"bash audit/NativeProof/lowering.sh {name}{option}":
        f"python3 -B audit/NativeProof/{name}.py{option}"
    for name in ("countdown_projection", "countdown_emitted", "assumption_ledger")
    for option in ("", " --mutations --compiled")
})
ARCHIVED_COMMAND.update({
    f"lake env bash audit/NativeProof/lowering.sh {name}":
        f"lake env python3 -B audit/NativeProof/{name}.py"
    for name in ("countdown_guard_keys", "countdown_occurrences")
})
ARCHIVED_COMMAND.update({
    f"bash audit/NativeProof/lowering.sh carrier_defaults{option}":
        f"python3 -B audit/NativeProof/carrier_defaults.py{option}"
    for option in ("", " --mutations --declarations")
})
SKIP = {".git", "target", ".lake", "site", "__pycache__", "node_modules"}
LIBRARIES = {"norito", "sha2", "simdutf8"}
REAL = "mask divrem search transfer codec fill ledger sha2 norito".split()


def listing(path):
    return json.loads(read(path, 2 << 20))["source_files"]


def hashes(tree, files):
    missing = [k for k in files if not (tree/k).is_file()]
    check(not missing, "missing source "+", ".join(missing[:5])+": check this packet in revision "+REVISION)
    with ThreadPoolExecutor(8) as pool:
        found = pool.map(lambda k: digest(read(tree/k, 64 << 20)), files)
        changed = [k for k, h in zip(files, found) if h != files[k]]
    check(not changed, "changed source "+", ".join(changed[:5]))


def sources(root, before):
    """The current tree is the recorded one, and every difference from the parent is saved."""
    old, new = listing(before/"sources.json"), listing(root/"sources.json")
    saved = {str(p.relative_to(root/"superseded")) for p in (root/"superseded").rglob("*") if p.is_file()}
    check(len(old) == PREVIOUS and old.keys() <= new.keys() and {k for k in old if old[k] != new[k]} <= saved <= new.keys(),
          "unsaved difference from the parent sources")
    hashes(ROOT, new)
    print("Matched", len(new), "current sources and", len(saved), "saved originals.", flush=True)


def previous(root, before, tmp, jobs):
    """Run the parent verifier, unchanged, in the tree that it was written for."""
    tree = tmp/"previous"

    def skip(folder, names):
        drop = SKIP | LIBRARIES if Path(folder) == ROOT/"libraries" else SKIP
        return [n for n in names if n in drop]
    shutil.copytree(ROOT, tree, symlinks=True, ignore=skip)
    shutil.copytree(root/"superseded", tree, dirs_exist_ok=True)
    hashes(tree, listing(before/"sources.json"))
    print("Restored all", PREVIOUS, "sources of the parent packet.", flush=True)
    r = subprocess.run([sys.executable, "-OBS", tree/HERE.relative_to(ROOT)/"semantics_packet.py", before, "--jobs", str(jobs)],
                       cwd=tree, env={"PATH": os.environ.get("PATH", ""), "TMPDIR": str(tmp)})
    check(r.returncode == 0, "the parent packet no longer verifies")
    shutil.rmtree(tree)


def unpacked(before, folder):
    """Lay the nested packets out as the sibling folders that the drivers expect."""
    at = before
    for name, sha in parent.parents("semantics"):
        at = dispatch.unpack(at/(name+".zip"), sha, folder)
    return at


def rows(path):
    """Obligations of one coverage run by ID."""
    found = None
    for line in read(path, 16 << 20).decode().splitlines():
        x = json.loads(line)
        if x.get("kind") == "proof-coverage":
            check(found is None, "two reports in "+path.name)
            found = x["obligations"]
    out = {x["id"]: x for x in found or ()}
    check(out and len(out) == len(found), "repeated or missing obligation in "+path.name)
    check(all(x["replayed"] and x["open_reason"] is None for x in found), "open obligation in "+path.name)
    return out


def regressions(root, before):
    r = root/"regression"
    total = {}
    for path in sorted((r/"coverage").glob("*.json")):
        now = rows(path)
        check(now == rows(r/"coverage-before"/path.name), "changed obligations in "+path.name)
        total[path.stem] = len(now)
    check(total == PINS["coverage"], "coverage counts")
    old = before/"regression/coverage"
    for name, count in total.items():
        if name.startswith("fix-") or name == "pin":
            doc = json.loads(read(old/((name.removeprefix("fix-") if name != "pin" else "norito")+".json"), 4 << 20))
            now = rows(r/"coverage"/(name+".json"))
            check({x["id"]: x["goal_digest"] for x in doc["obligations"]} == {k: x["goal_digest"] for k, x in now.items()} and count == len(now),
                  "goals differ from the parent packet in "+name)
    print("Compared", sum(total.values()), "obligations by ID before and after the repairs.", flush=True)

    passed, failed, ran = {}, set(), set()
    for path in sorted((r/"tests").glob("*.log")):
        lines = read(path, 16 << 20).decode().splitlines()
        results = [l.split() for l in lines if l.startswith("test result: ")]
        bad = [l.split()[1] for l in lines if l.startswith("test ") and l.endswith(" FAILED")]
        passed[path.stem] = sum(int(l[3]) for l in results)
        check(results and sum(int(l[5]) for l in results) == len(bad), "test log "+path.name)
        failed |= set(bad)
        ran |= {l.split()[1] for l in lines if l.startswith("test ") and l.endswith(" ok")}
    check(passed == PINS["tests"], "number of passed tests")
    # A test that ran out of time on the loaded machine must have passed when it was repeated.
    # The others are exporters that need a path, and the comparison with a Core file from an
    # unrecorded SHA-2 working copy. The README explains both.
    check(failed-ran == set(PINS["tests_without_inputs"]), "failed tests "+", ".join(sorted(failed-ran)))
    signed = read(r/"signed_norito.log", 4 << 20).decode()
    check("test result: ok. 2 passed; 0 failed;" in signed and signed.rstrip().endswith("signed exit 0") and
          signed.count(PINS["compiler"]) == 2, "signed Norito releases")
    log = read(r/"norito.log", 1 << 20).decode()
    marks = [l.split()[0] for l in log.splitlines() if l.endswith(("norito.ofuda", "release/norito"))]
    check(len(marks) == 4 and marks[:2] == marks[2:] == PINS["norito"] and log.rstrip().endswith("complete"), "locked rebuild")
    for name in ("norito-verify.log", "norito-verify2.log"):
        text = read(r/name, 1 << 20).decode()
        check("2810 accepted" in text and "accepted: Ofuda" in text, "independent verification")
    check(read(r/"evidence1", 1 << 20) == read(r/"evidence2", 1 << 20), "changed evidence")
    audited = 0
    for stage in ("SOURCES", "CASES", "FIXTURES", "MUTATIONS"):
        lines = read(r/"native_audit"/(stage+".log"), 16 << 20).decode().splitlines()
        script = read(ROOT/"formal/lean/audit/NativeProof/check.sh", 1 << 20).decode()
        asked = script.split(f"<<'{stage}'\n")[1].split(f"\n{stage}\n")[0].splitlines()
        # The KVSTORE command is one of the CASES, but it ran by itself. Its log is checked below.
        asked = [ARCHIVED_COMMAND.get(x, x) for x in asked if x != STORE]
        *done, last = [l.removeprefix("Passed ") for l in lines if l.startswith("Passed ")]
        check(sorted(done) == sorted(asked) and last == f"{len(done)} audit commands." and
              not any(l.startswith("Failed") for l in lines), "maintainer audit "+stage)
        audited += len(done)
    modules = read(r/"native_audit/MODULES.log", 16 << 20).decode().splitlines()
    check(modules[-1] == f"Compiled and independently checked {PINS['audit_modules']} NativeProof modules." and
          sum(l.startswith("Replayed ") for l in modules) == PINS["audit_modules"], "maintainer audit modules")
    store = read(r/"native_audit/KVSTORE.log", 16 << 20).decode()
    check(sum(l.endswith(" passed Lean and leanchecker.") for l in store.splitlines()) == PINS["store_proofs"] and
          "Traceback" not in store and "error:" not in store and store.rstrip().splitlines()[-1] == PINS["store_end"], "maintainer audit KVSTORE")
    reader = read(r/"native_audit/evidence_read_norito.log", 1 << 20).decode().splitlines()
    check(reader[-1] == "evidence_read exit 0" and reader[-2].endswith("accepted 2810 released certificates."), "independent certificate reader")
    print("Checked", sum(passed.values()), "tests, the Norito release sequence,", audited, "maintainer checks and", PINS["audit_modules"], "Lean modules.", flush=True)

    here = ROOT/"formal/search"
    for name, pin in PINS["search"].items():
        doc = json.loads(read(r/"search"/(name+".json"), 1 << 20))
        check(doc["findings"] == [] and doc["compiler"] == PINS["compiler"] and doc["counts"]["ran"] == pin["ran"] and
              doc["compared_functions" if name == "compiled" else "proved_claims_run"] == pin["claims"], "search report "+name)
        if name == "compiled":
            check(doc["driver"] == PINS["driver"] and doc["rewrites"] == pin["rewrites"], "compiled programs")
        for file, sha in doc["sources"].items():
            check(digest(read(here/file, 1 << 20)) == sha, "changed generator "+file)
    controls = read(r/"search/controls.log", 1 << 20).decode()
    check("NOT found" not in controls and sum(": found within " in l for l in controls.splitlines()) == PINS["planted"], "search controls")
    for name, file in (("goals", "goals.py"), ("native", "native.py")):
        doc, pin = json.loads(read(r/"search"/(name+".report"), 8 << 20)), PINS[name]
        for source, sha in doc["sources"].items():
            check(digest(read(here/source, 1 << 20)) == sha, "changed generator "+source)
        check(doc["counts"] == pin["counts"], "counts of "+file)
        check(sorted(k for k, x in doc["controls"].items() if x["found"]) == pin["found"] and
              sorted(k for k, x in doc["controls"].items() if not x["found"]) == pin["not_found"], "controls of "+file)
    goals, native = (json.loads(read(r/"search"/(n+".report"), 8 << 20)) for n in ("goals", "native"))
    emitted = json.loads(read(r/"search/emitted.report", 64 << 20))
    for source, sha in emitted["sources"].items():
        check(digest(read(here/source, 1 << 20)) == sha, "changed generator "+source)
    check(emitted["counts"] == PINS["emitted"]["counts"] and emitted["different"] == {} and
          emitted["stricter"] == PINS["emitted"]["stricter"] and emitted["controls"] and all(emitted["controls"].values()),
          "emitted C differs from the base version")
    check(goals["findings"] == [], "accepted false goal")
    check(native["different"] == {}, "compiled function differs")
    print("Read", len(PINS["search"]), "search reports and", PINS["planted"], "planted defects that they found.", flush=True)
    print("Both signed Norito releases passed. One test fails:", PINS["tests_failing"], flush=True)


def reals(root):
    """Recount the comparison of the real packages from the obligations of Ukehi and the transcript of Lean."""
    r = root/"real-goals"
    log = read(r/"vmreal.log", 1 << 20).decode()
    names = sorted(p.stem for p in (r/"packages").glob("*.json"))
    check(names == sorted(REAL) == sorted(p.stem for p in (r/"packages").glob("*.goals")) and log.rstrip().endswith("complete"),
          "missing real package")
    check("differs" not in log and "error" not in log.lower(), "different obligations of a real package")
    lean = {name: sha for sha, name in map(str.split, read(r/"lean-sources.sha256", 1 << 20).decode().splitlines())}
    check({"DataGoalGen.lean", "DataGoalSpec.lean", "DataGoalVM.lean", "data_goal.rs"} <= lean.keys(), "missing generator digest")
    for name, sha in lean.items():
        dispatch.recorded((dispatch.S1/name).relative_to(ROOT), sha)
    check(PINS["compiler"] in read(r/"compiler.sha256", 4096).decode(), "Core of another compiler")
    total = [0, 0, 0]
    for name in names:
        count, at = {}, None
        for line in read(r/"packages"/(name+".goals"), 256 << 20).decode().splitlines():
            if line.startswith("function "):
                at = int(line.split()[1])
                count[at] = 0
            else:
                count[at] += line.startswith("#")
        parts = log.split(f"== {name}\n")
        check(len(parts) == 2, "transcript of "+name)
        text = parts[1].split(f"== {name} took")[0]
        refused = [int(l.split()[2]) for l in text.splitlines() if l.startswith(name+" function ") and l.endswith(" refused by Lean")]
        check(set(refused) <= count.keys() and len(refused) == len(set(refused)), "refused functions of "+name)
        row = [len(count), len(count)-len(refused), sum(v for k, v in count.items() if k not in refused)]
        check(f"{name}: {row[0]} functions, {row[1]} equal, {row[2]} obligations\n" in text, "counts of "+name)
        total = [a+b for a, b in zip(total, row)]
    print(f"Recounted {total[2]} equal obligations in {total[1]} of {total[0]} functions of {len(names)} real packages.", flush=True)


def checks(root, before, evidence, tmp):
    for name, sha in PINS["reports"].items():
        check(digest(read(root/name/"report.json", 64 << 20)) == sha, "changed report "+name)
    sail = evidence/"qualification-sail-20261221"
    # The build products that runtime_repair.py compares with their recorded hashes.
    stage = evidence/"armv9-policy-20261222"
    source = stage/"armv9.c"
    (stage/"lib").mkdir(parents=True)
    shutil.copyfile(root/"policy/sail.c", stage/"lib/sail.c")
    for packed, target in (("bodies/armv9.c.gz", source), ("policy/armv9.gz", stage/"armv9"), ("policy/armv9.o.gz", stage/"armv9.o")):
        with gzip.open(root/packed) as f, target.open("wb") as out:
            shutil.copyfileobj(f, out)
    dispatch.run(HERE/"semantics_bodies.py", "--semantics", before, "--model", source,
                 "--sail", sail/"inputs/new/arm-v9.4-a/src", "--archive", root/"bodies")
    dispatch.run(HERE/"semantics_flags.py", "--semantics", before, "--integrated", evidence/"qualification-integrated-20261222",
                 "--packet", sail, "--arm", evidence/"qualification-dispatch-20261221/arm64", "--model", source,
                 "--sail", sail/"inputs/new/arm-v9.4-a/src", "--runtime", root/"runtime-replay", "--archive", root/"flags")
    dispatch.run(HERE/"semantics_threaded.py", "--bodies", root/"bodies", "--archive", root/"threaded")
    dispatch.run(HERE/"runtime_repair.py", "--evidence", evidence, "--archive", root/"runtime-repair")
    dispatch.run(HERE/"runtime_replay_packet.py", "--evidence", evidence, "--archive", root/"runtime-replay")
    shutil.rmtree(stage)
    for name in PINS["core"]:
        tool = dispatch.S1/(name+".py")
        # The later data_*.sh launchers accept only their own records.
        check(tool.is_file(), "missing "+tool.name+": check this packet in revision "+REVISION)
        dispatch.run(tool, "--archive", root/name)
    subprocess.run([ROOT/"formal/ledger/ledger.sh"], cwd=ROOT, check=True)
    regressions(root, before)
    reals(root)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
    a = p.parse_args()
    root = a.folder.resolve()
    dispatch.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        evidence = tmp/"evidence"
        evidence.mkdir()
        before = dispatch.unpack(root/"semantics.zip", SEMANTICS, evidence)
        sources(root, before)
        unpacked(before, evidence)
        checks(root, before, evidence, tmp)
        shutil.rmtree(evidence, ignore_errors=False)
        before = dispatch.unpack(root/"semantics.zip", SEMANTICS, tmp)
        previous(root, before, tmp, a.jobs)
    print("Verified the refinement, body, runtime and Core proofs, the validator repair and the previous packet. Assurance S0.")


if __name__ == "__main__":
    main()
