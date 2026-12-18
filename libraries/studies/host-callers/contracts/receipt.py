"""Reconcile one verified release with its cold coverage report and exact trial pins."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tomllib

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
from contracts import inventory
from libraries.studies.qualification import check_evidence, check_release, require
from report import MODULAR, read_export


def check_review(export, payload, receipt, locked):
    """Compare the unsigned review subject to the actual linked interfaces and grants."""
    data = payload.read_bytes()
    subject = json.loads(data)
    name = receipt["package"]["name"]
    manifests = {p.parent.name: tomllib.loads(p.read_text(encoding="utf-8"))
                 for p in export.glob("*/Kamotsu.toml")}

    def modules(package):
        seen, result, todo = set(), set(), [package]
        while todo:
            item = todo.pop()
            if item not in seen:
                seen.add(item)
                result.update(manifests[item]["library"]["modules"])
                todo.extend(manifests[item].get("dependencies", {}))
        return sorted(result)

    require(data == json.dumps(subject, sort_keys=True, separators=(",", ":")).encode()
            and subject["schema"] == "makoto.specification-review.v1"
            and subject["package"] == name and subject["kind"] == receipt["package"]["kind"]
            and subject["edition"] == receipt["edition"]
            and subject["language"] == manifests[name]["toolchain"]["makoto"]
            and subject["policy"] == receipt["package_policy"]["digest"]
            and subject["grants"] == receipt["capabilities"]["granted"]
            and subject["interfaces"] == receipt["interfaces"]
            and [i["module"] for i in subject["interfaces"]] == modules(name),
            f"{name} review subject differs from the release")
    require([d["package"] for d in subject["dependencies"]] == sorted(locked["dependencies"])
            == sorted(manifests.keys() - {name}), f"{name} review dependency inventory differs")
    for dep in subject["dependencies"]:
        package = dep["package"]
        grants = manifests[package].get("capabilities", {})
        require(dep["modules"] == modules(package)
                and dep["grants"] == sorted(k for k, value in grants.items() if value),
                f"{package} review modules or capabilities differ")
    digest = hashlib.sha256(b"makoto.review.v1\0" + data).hexdigest()
    print(f"{name} unsigned review subject sha256:{digest} covers {len(subject['interfaces'])} interfaces")


def check(export, release, lock, review=None):
    name, _, tree, rows = read_export(export, profile=MODULAR)
    pinned = inventory()[name]
    order = hashlib.sha256("".join(f"{key}\t{row['class']}\n" for key, row in rows.items()).encode())
    require(tree == pinned["strengthened"] and order.hexdigest() == pinned["ordered_ids_and_classes"],
            f"{name} differs from the strengthened trial")
    manifest = tomllib.loads((export / name / "Kamotsu.toml").read_text())
    coverage = json.loads((export / "coverage.json").read_bytes())
    receipt = json.loads((release / f"{name}.ofuda").read_bytes())
    grants = receipt["capabilities"]["granted"]
    declared = {k for k, v in manifest["capabilities"].items() if v}
    require(set(grants) == declared and len(grants) == len(declared), f"{name} capability mismatch")
    check_release(name, coverage, receipt, pinned["total"], MODULAR, grants)
    check_evidence(release / f"{name}.evidence", coverage, receipt)
    locked = tomllib.loads(lock.read_text())
    if review is not None:
        check_review(export, review, receipt, locked)
    toolchain = receipt["toolchain"]
    require(toolchain["ukehi_rules"] == 2 and toolchain["kernel"]["version"] == "4"
            and all(locked["toolchain"][key] == toolchain[key] for key in
                    ("saniwa_profile", "ukehi_rules", "kernel", "build", "portfolio", "prelude", "proof_library")),
            f"{name} unexpected toolchain or lock")
    require(len(locked["obligation"]) == len(rows)
            and {o["id"]: o["goal"] for o in locked["obligation"]} ==
                {k: v["goal_digest"] for k, v in rows.items()}, f"{name} goal lock differs")
    selected = []
    for key, row in rows.items():
        require("test_reduction" not in row and "modular_goal_digest" not in row
                and row["translation"] != "closed_test", f"Unexpected closed test reduction for {key}")
        require(row["evidence_profile"] != "makoto-linear/4-finite-contracts/1",
                f"Unexpected finite contract evidence for {key}")
        if row["evidence_profile"] == "makoto-linear/4-contract-models/1":
            require(row["class"] == "assert" and row["translation"] == "direct",
                    f"Unexpected model preparation for {key}")
            selected.append(key)
    # Bind the complete ordered model proof inventory, including newly covered calls.
    model_ids = hashlib.sha256("".join(key + "\n" for key in selected).encode()).hexdigest()
    require(len(selected) == pinned["model_proofs"] and model_ids == pinned["model_ids_sha256"],
            f"Changed model proof inventory for {name} ({len(selected)} assertions)")
    print(f"{name} matched {len(rows)} obligations, {len(selected)} contract model proofs, no assumptions or axioms")
    for path in (lock, release / f"{name}.ofuda", release / name):
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="directory with sibling libraries and coverage.json")
    parser.add_argument("release", type=Path, help="verified artifact directory containing the Ofuda and evidence")
    parser.add_argument("lock", type=Path, help="Kamotsu.lock from the locked build")
    parser.add_argument("--review", type=Path, help="compare the unsigned payload from review --write")
    args = parser.parse_args()
    check(args.export, args.release, args.lock, args.review)
