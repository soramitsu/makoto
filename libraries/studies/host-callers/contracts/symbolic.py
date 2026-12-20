"""Exercise each pinned definition from a non-test caller on arbitrary inputs.

Append private callers to a disposable copy of one services export. Each calls
one model twice, then compares its return and every write. This deliberately
uses the current catalog's restricted signature syntax. Fail on unfamiliar
declarations instead of skipping them or inventing test arguments.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
import contracts
import report as coverage
from libraries.studies.qualification import check_evidence, check_release, isolated_env, require, snapshot

PREFIX = "symbolic_pair_"
PROFILE = "makoto-linear/4-symbolic-models/1"
CAPABILITIES = {
    "iroha": ["alloc", "net", "rand", "time"],
    "iroha_p2p": ["alloc", "fs", "net", "rand", "time"],
    "iroha_config": ["alloc", "fs"],
}
# Match the catalog's return types exactly so a same-line precondition
# cannot be consumed as part of the type.
VALUE = r"(?:\w+|\[\w+;\s*\d+\])"
SIGNATURE = re.compile(rf"\s*(?:pub )?fn (\w+)\s*\(([^()]*)\)(?:\s*->\s*(Option<{VALUE}>|{VALUE}))?")


def caller(declaration):
    signature = SIGNATURE.match(declaration)
    require(signature is not None, "Unknown model signature")
    name, parameters, result = signature.groups()
    guard = re.split(r"\bensures\b|\{|;[ \t]*(?:\n|$)", declaration[signature.end():], 1)[0].strip()
    require(not guard or guard.startswith("requires "), f"Unsupported contract for {name}")
    params = [arg.strip() for arg in parameters.rstrip().rstrip(",").split(",") if arg.strip()]
    paired, equal_inputs, comparisons = [], [], []
    left, right = [], []
    second_guard = guard
    for param in params:
        key, ty = map(str.strip, param.split(":", 1))
        require(re.fullmatch(r"\w+", key) and ty, f"Unsupported parameter {param}")
        prefix = "&mut " if ty.startswith("&mut ") else "&" if ty.startswith("&") else ""
        left.append(prefix + key)
        other = key
        # Both calls may share read-only loans. Give owned inputs independent
        # storage and compare mutable outputs after their respective writes.
        if prefix != "&":
            other = "other_" + key
            paired.append(f"{other}: {ty}")
            equal_inputs.append(f"{key} == {other}")
            if prefix:
                comparisons.append(f"{key} == {other}")
            second_guard = re.sub(rf"\b{key}\b", other, second_guard)
        right.append(prefix + other)
    first = f"{name}({', '.join(left)})"
    second = f"{name}({', '.join(right)})"
    if result:
        first = "let first_value = " + first
        second = "let second_value = " + second
        comparisons.insert(0, "first_value == second_value")
    require(comparisons, f"No observable outputs for {name}")
    requires = [guard] if guard else []
    if second_guard != guard:
        requires.append(second_guard)
    if equal_inputs:
        requires.append("requires " + " && ".join(equal_inputs))
    lines = ["", f"fn {PREFIX}{name}({', '.join(params + paired)})"]
    lines.extend("    " + req for req in requires)
    lines.extend(["{", f"    {first};", f"    {second};", f"    assert {' && '.join(comparisons)};", "}", ""])
    return name, "\n".join(lines)


def instrument(directory, pins):
    expected = set()
    for path in sorted(directory.glob("*/src/*.mkt")):
        target = path.with_name(path.name.replace(".spec.mkt", ".mkt"))
        for part in path.read_text().split("#[contract_model(")[1:]:
            attribute, declaration = part.split(")]", 1)
            name, text = caller(declaration)
            key = f"{target.stem}::{name}"
            item = f"{target.stem}::{PREFIX}{name}"
            require(item not in expected and pins.get(key) == json.loads(attribute), f"Unexpected model {key}")
            require(target.is_file(), f"No implementation for {key}")
            expected.add(item)
            with target.open("a", encoding="utf-8") as stream:
                stream.write(text)
    return expected


def prepare(export, name, directory):
    for manifest in export.glob("*/Kamotsu.toml"):
        shutil.copytree(manifest.parent, directory / manifest.parent.name,
                        ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    root, _, original = coverage.inventory(directory)
    require(root == name and original == contracts.inventory()[name]["strengthened"],
            f"Expected the pinned {name} model export")
    expected = instrument(directory, contracts.models())
    _, _, tree = coverage.inventory(directory)
    require(tree != original, "No symbolic callers added")
    return expected, tree


def check(name, expected, tree, path):
    inventory = contracts.inventory()[name]
    require(len(expected) == inventory["functions"], "Missing model declarations")
    rows = coverage.read(path, name, tree, profile=coverage.MODULAR).values()
    added = [row for row in rows if row["id"].split("#")[0] in expected]
    original = "".join(f"{row['id']}\t{row['class']}\n" for row in rows
                       if row["id"].split("#")[0] not in expected)
    require(len(rows) == inventory["total"] + len(added)
            and hashlib.sha256(original.encode()).hexdigest() == inventory["ordered_ids_and_classes"],
            "Original ordered obligation inventory changed")
    assertions = [row for row in added if row["class"] == "assert"]
    require(len(assertions) == len(expected) and {r["id"].split("#")[0] for r in assertions} == expected,
            "Expected a distinct assertion for every model")
    failed = [row["id"] for row in rows if not row["replayed"]]
    require(not failed, f"Unproved obligations in {name} with symbolic callers {failed}")
    methods = Counter(r["evidence_profile"] for r in assertions)
    require(methods[PROFILE] and all(r["evidence_profile"] in (coverage.MODULAR, PROFILE) for r in added),
            "Expected modular symbolic proofs")
    selected = sorted(row["id"] + "\n" for row in assertions if row["evidence_profile"] == PROFILE)
    require(hashlib.sha256("".join(selected).encode()).hexdigest() == inventory["symbolic_assertions_sha256"],
            f"Changed symbolic assertion inventory for {name}")
    print(f"{name} replayed {len(added)} extra obligations across {len(expected)} callers, "
          f"{methods[PROFILE]} assertions used the symbolic selector")


def release(tool, directory, name, report, output):
    """Independently verify the additional proofs before retaining a locked rebuild."""
    package = directory / name
    artifact = package / "target/release" / name
    ofuda = artifact.with_suffix(".ofuda")
    policy = HERE.parent / "diagnostics/client-policy.toml" if name == "iroha" else package / "Kotowari.toml"
    env = isolated_env(directory.parent)
    build_env = dict(env, KAMOTSU_EVIDENCE_CACHE=str(directory.parent / "witness-cache"))
    measured = json.loads(report.read_bytes())
    first = None
    for flags in ([], ["--locked"]):
        subprocess.run([tool, "build", "--release", "--unreviewed", *flags],
                       cwd=package, env=build_env, check=True)
        subprocess.run([tool, "verify", "--unreviewed", "--policy", policy, ofuda, artifact],
                       cwd=package, env=env, check=True)
        if first is None:
            receipt = json.loads(ofuda.read_bytes())
            check_release(name, measured, receipt, measured["total"], coverage.MODULAR, CAPABILITIES[name])
            check_evidence(artifact.with_suffix(".evidence"), measured, receipt)
            first = snapshot(package)
            (package / "target").rename(directory.parent / "first")
        else:
            require(first == snapshot(package), f"{name} locked rebuild differs")
    shutil.copytree(artifact.parent, output)
    shutil.copy2(package / "Kamotsu.lock", output)
    print(f"{name} independently verified both builds and reproduced {len(first)} files")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="services export containing the root and sibling dependencies")
    parser.add_argument("name", choices=sorted(contracts.inventory()))
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--report", type=Path, help="retain the complete additional coverage report")
    parser.add_argument("--release", type=Path, help="verify both builds and save the release in a new directory")
    args = parser.parse_args()
    if args.release and args.release.exists():
        parser.error("--release requires a new directory")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        directory = work / "pairs"
        expected, tree = prepare(args.export, args.name, directory)
        report = work / "coverage.json"
        subprocess.run([args.kamotsu.resolve(), "--package", directory / args.name,
                        "proof-coverage", "--report", report], env=isolated_env(work), check=True)
        check(args.name, expected, tree, report)
        if args.report:
            shutil.copyfile(report, args.report)
        if args.release:
            release(args.kamotsu.resolve(), directory, args.name, report, args.release)


if __name__ == "__main__":
    main()
