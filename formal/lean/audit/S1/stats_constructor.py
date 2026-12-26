"""Replay the separate ordered-pair constructor extension and compare canonical Core with saved Ukehi rows.

Use --inputs with the inputs directory of a real_goals.py run and optionally
--names to select packages. --archive adds the seven acceptance fixtures,
SHA-2 and Norito from a second real_goals.py archive run. --reviewed checks
the Windows Ofuda inventory. This comparison trusts the saved normalized
Ukehi text and does not add coverage to Goal.walk.
"""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

import real_goals as real

HERE = Path(__file__).resolve().parent
MACHINE = real.data_goal.machine
CHECK = real.require
BASE = ("StatsRefinement", "StatsRefinementTerms")
PROOFS = ("StatsConstructor", "StatsConstructorLogic", "StatsConstructorChecked",
          "StatsConstructorRun", "StatsConstructorVerdict", "StatsConstructorCases")
TARGETS = ("Plan.inventory", "validity_iff", "contract_iff", "checked_iff", "runs", "sound",
           "verdict_iff", "accepts", "rejects", "Cases.valid", "Cases.invalid", "Cases.unsupported")


def printer():
    # Use the same normalization and balanced canonical reader as real_goals.py.
    return ("import DataBytes\nopen Makoto.S1 Schema Raw Full Goal\n" +
            real.fragment("DataGoalVM.lean", "private def spelled ", "private def functions ") +
            "\ndef realGoalRows := shown\n\n" +
            real.fragment("RealGoals.lean", "private def joinBytes ", "private def decoded ") +
            "def statsFixture (bytes : List UInt8) : Option Program := do\n"
            "  let tree ← jsonAt (bytes.length+1) bytes\n"
            "  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packBlocks 20 bytes))\n"
            "  Schema.decode tree\n\n"
            "theorem statsCanonical (bytes : List UInt8) : statsFixture bytes = decodeAll bytes := by\n"
            "  simp only [statsFixture,decodeAll,decodeAt,balancedPack]\n")


def replay(args):
    tree = args.work / "proof"
    tree.mkdir()
    version = (real.ROOT / "formal/lean/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    CHECK(subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"),
          f"expected Lean {version}")
    modules = {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in BASE}
    modules.update({n: (HERE / (n + ".lean")).read_text(encoding="utf-8")
                    for n in (*PROOFS, "StatsConstructorObserve")})
    modules["StatsConstructorPrinter"] = printer()
    deps = [d for src in modules.values() for d in MACHINE.scalar.imports(src) if d not in modules]
    known = {**real.data_goal.parents(), **real.data_goal.sources()}
    prior = MACHINE.closure(known, deps)
    MACHINE.load_dependencies(tree, [args.checked.resolve()], prior)
    MACHINE.replay(tree, modules, 2)
    targets = ["Makoto.S1.Raw.Full.StatsConstructor." + t for t in TARGETS] + ["statsCanonical"]
    audit = MACHINE.scalar.verified.theorem_audit(
        [*BASE, *PROOFS, "StatsConstructorPrinter"], targets, ["StatsConstructorCases", "StatsConstructorPrinter"])
    result = MACHINE.execute(tree, ["--stdin"], audit)
    CHECK(len(result) == 1 and result[0].startswith("Audited "), "assumption audit")
    print(result[0], flush=True)
    return tree, {n: real.sha(src.encode()) for n, src in sorted(modules.items())}


def archive_info(folder):
    """Check the recorded export digests, including the release patch to SHA-2."""
    root = real.ROOT / "libraries"
    helpers = runpy.run_path(str(root / "checkout.py"))
    pins = helpers["load_export_sources"](root)
    patches = helpers["release_patches"](root, pins)
    digests = {n: patches.get(n, pins[n])["sha256"] for n in (*real.LIBRARIES, "simdutf8")}
    report = real.read(folder.parent / "report.json")
    CHECK(report["suite"] == "archive" and report["libraries"] == digests, "archive library pins")
    return report


def compare(raw, expected, actual):
    program = json.loads(raw, object_pairs_hook=real.unique)
    name = program["package"]
    digest = "sha256:" + real.sha(b"makoto.core.v1\0" + raw)
    CHECK(expected["core"] == digest and name == expected["name"] == actual["name"] and
          program["entry"] == expected["entry"] == actual["entry"], f"{name} identity")
    bodies = [{"id": k, "name": f["name"]["module"] + "::" + f["name"]["name"]}
              for k, f in enumerate(program["fns"]) if f["body"] is not None]
    CHECK(expected["bodies"] == bodies == [dict(id=x["id"], name=x["name"]) for x in actual["bodies"]],
          f"{name} function inventory")
    wanted = {b["name"]: [] for b in bodies}
    CHECK(len(wanted) == len(bodies), f"{name} duplicate function")
    seen = set()
    for row in expected["goals"]:
        key, item = row["id"], row["item"]
        CHECK(key not in seen and key.startswith(item + "#"), f"{name} duplicate or malformed {key}")
        seen.add(key)
        if row["kind"] == "function":
            CHECK(item in wanted and row["text"].startswith(key[len(item):] + " "), f"{name} identity {key}")
            wanted[item].append(row)
    matched = []
    for row in actual["bodies"]:
        item, lines = row["name"], row["goals"]
        if lines is None:
            CHECK(row["valid"] is None, f"{item} verdict without questions")
            continue
        refs = wanted[item]
        CHECK(row["valid"] is True and len(lines) == 3 and lines == [g["text"] for g in refs] and
              [g["class"] for g in refs] == ["refinement", "refinement", "postcondition"],
              f"{item} invalid contract or different constructor questions")
        matched.extend(g["id"] for g in refs)
    return dict(name=name, core=digest, bodies=len(bodies), matched=matched)


def controls(work, original):
    """Change real Echo Core without touching the reference package."""
    tests = {}
    for name in ("order", "post", "predicate", "clause", "width"):
        p = json.loads(original, object_pairs_hook=real.unique)
        f, = [f for f in p["fns"] if f["name"] == {"module": "echo", "name": "empty_stats"}]
        fields = f["body"][0]["kind"]["Let"]["rv"]["Struct"]["fields"]
        if name == "order":
            fields[1]["Const"]["Int"]["value"] = "1"
        elif name == "post":
            first = f["ensures"][1]["prop"]["kind"]["Binary"][1]
            first["kind"]["Binary"][2]["kind"]["Int"] = "1"
        elif name == "predicate":
            op = p["types"][f["ret"]["Refined"]]["Refine"]["pred"]["kind"]["Binary"]
            op[1], op[2] = op[2], op[1]
        elif name == "clause":
            f["ensures"].pop(0)
        elif name == "width":
            fields[0]["Const"]["Int"]["ty"] = "U32"
        changed = json.dumps(p, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
        CHECK(changed != original, f"unchanged control {name}")
        path = work / ("control-" + name + ".json")
        path.write_bytes(changed)
        tests[path] = name
    return tests


def check_controls(tests, rows):
    for label, actual in zip(tests.values(), rows, strict=True):
        row, = [b for b in actual["bodies"] if b["name"] == "echo::empty_stats"]
        if label in ("order", "post"):
            CHECK(row["valid"] is False and len(row["goals"]) == 3, f"missed false {label}")
        else:
            CHECK(row["goals"] is None and row["valid"] is None, f"accepted changed {label}")
    if tests:
        print("Echo controls found two false claims and refused three altered shapes.")


def check(args):
    args.work = args.work.resolve()
    args.work.mkdir()
    inputs = args.work / "inputs"
    inputs.mkdir()
    names = args.names or sorted(p.stem for p in args.inputs.glob("*.ukehi"))
    CHECK(names and len(set(names)) == len(names), "missing or duplicate packages")
    cases = [(n, args.inputs, False) for n in names]
    archive = None
    if args.archive:
        archive = archive_info(args.archive)
        cases += [(n, args.archive, True) for n in real.SUITES["archive"]]
    verified = {}
    tests = {}
    build = None
    for name, folder, linked in cases:
        CHECK(name and name == Path(name).name, "invalid package name")
        raw = (folder / (name + ".json")).read_bytes()
        expected = real.read(folder / (name + ".ukehi"))
        if linked:
            CHECK(archive["packages"][name]["core"] == expected["core"], f"{name} archived Core")
        elif args.reviewed:
            CHECK(name not in real.PROVIDER or args.provider, "missing provider archive directory")
            doc = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
            real.release(name, expected, doc)
            identity = (doc["codegen"]["target"], doc["toolchain"]["build"])
            CHECK(build is None or build == identity, "mixed targets or builds")
            build = identity
        path = inputs / (("archive-" if linked else "input-") + name + ".json")
        path.write_bytes(raw)
        verified[path] = (name, linked, expected)
        if not linked and name == "echo" and args.reviewed:
            tests = controls(inputs, raw)
    tree, sources = replay(args)
    lines = MACHINE.execute(tree, ["--run", "StatsConstructorObserve.lean", *verified, *tests])
    rows = [json.loads(line, object_pairs_hook=real.unique) for line in lines]
    results = []
    for (path, (name, linked, expected)), actual in zip(verified.items(), rows[:len(verified)], strict=True):
        report = compare(path.read_bytes(), expected, actual)
        CHECK(report["name"] == name, f"wrong package {name}")
        if name == "echo" and args.reviewed:
            ids = ["echo::empty_stats#" + loc for loc in
                   ("s1.refinement.1", "s2.refinement.1", "s2.postcondition.1")]
            CHECK(report["matched"] == ids, "wrong Echo constructor inventory")
        label = "archive" if linked else "input"
        print(label, name, report["bodies"], "bodies,", len(report["matched"]), "constructor questions")
        results.append(dict(report, group=label))
        path.with_suffix(".constructor.json").write_text(json.dumps(actual, sort_keys=True) + "\n")
    check_controls(tests, rows[len(verified):])
    report = dict(packages=results, sources=sources, reviewed_build=build, controls=list(tests.values()),
                  archive_digests=archive["libraries"] if archive else None)
    (args.work / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Constructor extension only. Main Goal.walk coverage unchanged.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new output directory")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    parser.add_argument("--inputs", type=Path, required=True, help="saved .json and .ukehi pairs")
    parser.add_argument("--names", nargs="+", help="selected package names, default all pairs")
    parser.add_argument("--archive", type=Path, help="inputs from real_goals.py --suite archive")
    parser.add_argument("--reviewed", type=Path, help="bind the ordered Windows Ofuda inventory")
    parser.add_argument("--provider", type=Path, help="reviewed provider release directory")
    check(parser.parse_args())


if __name__ == "__main__":
    main()
