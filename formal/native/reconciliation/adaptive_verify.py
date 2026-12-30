#!/usr/bin/env python3
"""Reproduce two Apple ARM64 NiuePay builds and verify the measured batch code.

The default reader never runs an archived program. Pass --tools explicitly
to invoke the trusted local compiler pair and rebuild the measured links.
The solver and instruction semantics are part of this maintainer check.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
import subprocess
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import adaptive_proof, arm, verify
else:
    import adaptive_proof
    import arm
    import verify

import adaptive
import adaptive_checks
import leading
import collected
import local_ref
import mixes
import payment_first
import residual
import room_chain
import valid_first
import valid_first_checks as timings

require = arm.require
TOOLS = {
    "kamotsu": "c00d5e239add3790632bf8b562dfe5ca62be6c09f2809c69220efd79c22a19a0",
    "makotoc": "e5340b55b1f83881117e01eaa325b7526fd1155e0aaaccec4b1186d7dda5142a",
}
# Ofuda, lock, number of witnesses, C, object, ARM64 function, slices image.
BUILDS = {
    "adaptive": (
        "f094d452964e3be6fc8b30bde5c762e7401d6d9040e2694e01758ff28b72062b",
        "4726f1b895c783c4a94d97268cd7bdc805d5b6f72a1463fe5ed35cf42cd289eb",
        1959, adaptive_checks.GUARDED.source, adaptive_checks.GUARDED.obj, arm.CALLER_BODIES["GUARDED"],
        "823b077e95cbb7a7da710b8e629f762af78ff3b4b34110dc0d0b2fb91d87ed98"),
    "valid-first": (
        "86253fd60d9ffa33cfd7f9f2c9b6ebd92bff62cd509324592f0386f471b376d4",
        "9fb3a914c1737bdf026ce42135abb43206f58366e8638c9a76767b938e5dcfcd",
        1738, timings.SOURCE, timings.OBJECT, arm.CALLER_BODIES["OPTIMIZED"],
        "2e864f5511309ecf8f489f95ced956c7c6b8b72860fc4e6ad782fa24546acab6"),
}


def release(root, name):
    if name == "collected":
        receipt = "eb5bb7118934204067da2b144ba7c5a96f78b28e39e304a99808d3b6c059d967"
        lock = "6aa80626a20d750d82fc2d885832e218df9ea58d3861cd77219a294e3d662970"
        total, unit, sources = 1756, collected.BUILD.source, collected.SOURCES
    elif name == "leading":
        receipt = "ed19f4e9faecd00db3260c2444783776b0add1916c77b5c42f447fbcd0148058"
        lock = "3b1ad5e54cc366d79955c3cd1b12a3c3146f14007aa98065f6ea0013415aedc5"
        total, unit, sources = 1756, leading.BUILD.source, leading.SOURCES
    elif name == "residual":
        receipt = "f6d09a431fbf695d56bc74c886f9ed31c29471b4e66ef66a640fdc51cba29537"
        lock = "737b7ea206f67972a99ddee1dc568d545a851a603754d9081b442aee473aa420"
        total, unit, sources = 1756, residual.BUILD.source, residual.SOURCES
    elif name == "payment-first":
        receipt = "03a6a8dc6efdf61c0571a00e552a13350c288f8e6f4c203ad0b6500c1d68c9f3"
        lock = "2840c3f90fc8d658a5403d0a551ffaeaf7080dec5f38087d959bda01b2ed329b"
        total, unit, sources = 1755, payment_first.BUILD.source, payment_first.SOURCES
    else:
        receipt, lock, total, unit, *_ = BUILDS[name]
        sources = adaptive.SOURCES if name == "adaptive" else valid_first.SOURCES
    original = root / "package"
    files = verify.inventory(original)
    require(files == verify.inventory(root / "locked"), "locked artifact or source differs")
    for path, digest in {**sources, "Kamotsu.lock": lock}.items():
        require(files.pop(path) == digest, f"changed {path}")
    prefix = "target/release/" + verify.NAME
    receipt_bytes = (original / (prefix + ".ofuda")).read_bytes()
    require(verify.identifier("ofuda", receipt_bytes) == "sha256:" + receipt, "unrecognized receipt")
    data = json.loads(receipt_bytes)
    core = (original / prefix).read_bytes()
    require(data["artifact"] == {"name": verify.NAME, "size": len(core),
                                 "digest": verify.identifier("artifact", core)}
            and data["core"] == verify.identifier("core", core), "changed Core")
    del files[prefix + ".ofuda"], files[prefix]
    inputs = [{"path": k, "role": v, "digest": verify.identifier("source", (original / k).read_bytes())}
              for k, v in verify.SOURCES.items()]
    require(data["sources"] == {"files": inputs,
                               "tree": verify.identifier("source-tree", verify.canonical(inputs))},
            "source inventory differs")
    require(data["summary"] == {"proved": total, "assumed": 0, "open": 0, "total": total},
            "unexpected proof summary")
    require(data["assumptions"] == [] and data["partial"] == [] and data["intrinsics"] == [],
            "nonempty trust ledger")
    proofs = data["obligations"]
    require(len(files) == len(proofs) == len({o["id"] for o in proofs}) == total,
            "wrong obligation count")
    for o in proofs:
        require(o["status"] == "proved" and o["axioms"] == [], "unproved or assumed goal")
        path = prefix + ".evidence/" + o["evidence"].removeprefix("sha256:")
        require(path in files and verify.identifier("evidence", (original / path).read_bytes())
                == o["evidence"], "wrong evidence bytes")
        del files[path]
    require(mixes.digest(root / "kernel.c") == unit, "changed emitted C")
    return {"ofuda": receipt, "artifact": data["artifact"]["digest"], "obligations": total,
            "evidence_kind": data["codegen"]["evidence_kind"], "c_sha256": unit}


def checked_link(folder, name, kind, program, expected):
    _, _, _, unit, obj, body, slices = BUILDS[name]
    inputs = {**verify.DRIVERS, "main.rs": timings.DRIVERS[kind], "selfcheck.rs": local_ref.DELTA,
              "kernel.c": unit, "kernel.o": obj,
              "measure": slices if kind == "slices" else expected["image_sha256"]}
    require(room_chain.files(folder, inputs) == inputs, "changed measured build inputs")
    require(arm.linked(folder / "measure") == program and sha256(program).hexdigest() == body,
            "measured instruction mismatch")
    return {k: inputs[k] for k in ("kernel.o", "measure")}


def relink(folder):
    with TemporaryDirectory(prefix="niue-relink-") as tmp:
        return verify.rebuild(folder, {"thread_cpu": True}, Path(tmp))


def goals(machine, before="adaptive", after="valid-first"):
    def read(name):
        path = machine / name / "package/target/release" / (verify.NAME + ".ofuda")
        return {o["id"]: (o["class"], o["goal"]) for o in json.loads(path.read_bytes())["obligations"]}

    old, new = read(before), read(after)
    common = old.keys() & new.keys()
    return {"retained_ids": len(common), "same_goals": sum(old[k] == new[k] for k in common),
            "retired": len(old.keys() - common), "added": len(new.keys() - common)}


def shared_core(machine, delta, expected, names=BUILDS):
    """Check the contract and identify the exact extent of the shared Core."""
    def read(path):
        raw = (path / "package/target/release" / verify.NAME).read_bytes()
        def clean(obj):
            obj.pop("span", None)
            return obj
        return verify.identifier("core", raw), json.loads(raw, object_hook=clean)

    digest, original = read(delta / "delta-run")
    require(digest == expected, "different induction Core")
    changes = {"record_batch": ["body", "locals"], "add_room": ["ensures"],
               "record_room": ["body", "locals", "params"]}
    for name in names:
        _, other = read(machine / name)
        verify.expect("Core fields", sorted(other), sorted(original))
        for key in original.keys() - {"fns", "lemmas"}:
            verify.expect(key, other[key], original[key])
        old = original["fns"]
        new = other["fns"]
        # Numeric targets through merge_room (17) keep their original indices.
        # The private row implementation moved and acquired four helpers.
        for i, fn in enumerate(old):
            item = fn["name"]["name"]
            alt = new[i if i < 18 else i + 4 if i > 18 else 21]
            verify.expect("function fields", sorted(alt), sorted(fn))
            diff = sorted(k for k in fn if verify.canonical(fn[k]) != verify.canonical(alt[k]))
            verify.expect(item, diff, changes.get(item, []))
        verify.expect("new functions", [new[j]["name"]["name"] for j in (18, 19, 20, 22)],
                      ["valid_payment", "valid_maintenance", "record_mixed", "mixed_kinds"])
        require(len(new) == len(old) + 4, "function inventory")
    return {"reference": digest, "changed_fields": changes, "excluded": ["span", "lemmas"]}


def qualify(machine, study, candidate, *, tools=None, lean_bin=None, mutations=False,
            repeat_archive=None, replay_lrat=False):
    if tools is not None:
        require(room_chain.files(tools, TOOLS) == TOOLS, "need the matching trusted compiler pair")
    first = candidate / "first"
    command = ["sh", arm.CALLER_DIR / "adaptive_caller.sh", study, "--candidate", first / "chain"]
    if lean_bin is not None:
        command.extend(["--lean-bin", lean_bin])
    if mutations:
        command.append("--mutations")
    env = dict(os.environ, TIMED_CLOSURE=str(arm.checker_path(arm.TIMED)),
               MACHO_IMAGE=str(arm.checker_path("image")), BATCH_ADAPTER=str(arm.checker_path(arm.ADAPTER)))
    result = subprocess.run(command, env=env, capture_output=True)
    require(result.returncode == 0, result.stderr.decode())
    calling = json.loads(result.stdout)
    timing = (timings.compare(candidate, repeat_archive) if repeat_archive is not None
              else timings.replay(candidate))
    result = {"caller": calling, "source_replay_and_relink": tools is not None,
              "timing": timing, "builds": {}}
    for name in BUILDS:
        root = machine / name
        audit = release(root, name)
        folders = {k: study / ("faster-" + k) if name == "adaptive" else first / k
                   for k in ("slices", "chain")}
        caller_id = arm.AFTER if name == "adaptive" else "candidate"
        expected = calling["images"][caller_id]
        program = arm.linked(folders["chain"] / "measure")
        for kind, folder in folders.items():
            audit[kind] = checked_link(folder, name, kind, program, expected)
        if tools is not None:
            with TemporaryDirectory(prefix="niue-source-") as tmp:
                audit["replay"] = verify.replay(root.resolve(), tools.resolve(), Path(tmp), {})
            with ThreadPoolExecutor(max_workers=2) as pool:
                for kind, link in zip(folders, pool.map(relink, folders.values()), strict=True):
                    audit[kind]["relink"] = link
        report = adaptive_proof.verify_body(program)
        require(report["frame_bytes"] == expected["batch_frame"]
                and report["sha256"] == expected["batch_sha256"], "unbound batch call")
        audit["batch"] = report
        if replay_lrat:
            replay = adaptive_proof.lrat_audit(program, root / "lrat", mutations=mutations)
            count = sum(sum(ends.values()) for ends in report["paths"].values())
            require(replay["body"] == report["sha256"] and replay["paths"] == count,
                    "different refutation coverage")
            audit["lrat"] = replay
        if mutations:
            audit["controls"] = adaptive_proof.controls(program)
        result["builds"][name] = audit
    result["goal_changes"] = goals(machine)
    if replay_lrat:
        rows = core_rows(machine, machine / "core-rows", mutations=mutations)
        for name, data in rows.items():
            require(data["ofuda"] == result["builds"][name]["ofuda"], "unbound row proof")
            result["builds"][name]["core_row"] = data
    return result


def core_rows(machine, evidence, solver=None, mutations=False, names=BUILDS):
    """Check the adaptive row projections against the bound release bytes."""
    reports = {}
    for name in names:
        root = machine / name
        accepted = release(root, name)
        raw = (root / "package/target/release" / verify.NAME).read_bytes()
        core = verify.identifier("core", raw)
        require(verify.identifier("artifact", raw) == accepted["artifact"], "unbound Core")
        cnf, sites, rejected = adaptive_proof.row_formula(json.loads(raw)["fns"], name, mutations)
        proof = adaptive_proof.core_binding.certify(cnf, evidence / name, solver, 120)
        reports[name] = {"core": core, "ofuda": accepted["ofuda"],
                         "formula_and_proof": proof, "statements": sites}
        if mutations:
            reports[name]["rejected"] = rejected
    require({f.name for f in evidence.iterdir()} == set(reports), "unexpected Core evidence")
    return reports


def projection_observations(argv):
    """Export the independent row proofs or symbolic CPU observations."""
    parser = argparse.ArgumentParser(description=projection_observations.__doc__)
    parser.add_argument("machine", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--rows", nargs="+")
    mode.add_argument("--sample")
    parser.add_argument("--body", type=Path)
    parser.add_argument("--layout", type=Path)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args(argv)
    if args.rows:
        result = core_rows(args.machine, args.machine / "core-rows")
        for name in args.rows:
            result.update(core_rows(args.machine, args.machine / name / "core-rows", names=(name,)))
        return result
    if not (args.body and args.layout):
        parser.error("--sample requires --body and --layout")
    receipt = release(args.machine / args.sample, args.sample)
    raw = args.body.read_bytes()
    variants = {"residual": residual, "leading": leading, "collected": collected}
    if args.sample in variants:
        require(sha256(raw).hexdigest() == variants[args.sample].BUILD.batch, "different ARM64 batch")
    layout, edits = json.loads(args.layout.read_bytes())
    words = struct.unpack(f"<{len(raw)//4}I", raw)
    graph = adaptive_proof.sample_graph(words, layout)
    outcomes = []
    if args.mutations:
        for _, pc, word in edits:
            changed = list(words)
            changed[pc] = word
            try:
                adaptive_proof.sample_graph(changed, layout)
            except ValueError as exc:
                outcomes.append(str(exc))
            else:
                outcomes.append(None)
    return [receipt, graph, outcomes]


def main():
    if sys.argv[1:2] == ["--projection-observations"]:
        print(json.dumps(projection_observations(sys.argv[2:])))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("machine", "study", "candidate"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, help="recheck the caller with Lean 4.30.0")
    parser.add_argument("--tools", type=Path, help="trusted frozen kamotsu and makotoc binaries")
    parser.add_argument("--repeat-archive", type=Path, help="also check a second timing archive")
    parser.add_argument("--replay-lrat", action="store_true", help="check all retained refutations")
    parser.add_argument("--delta-archive", type=Path, help="rebuild conditional induction over Delta")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--require-faster", action="store_true")
    result = vars(parser.parse_args())
    gate = result.pop("require_faster")
    delta = result.pop("delta_archive")
    if delta is not None:
        if result["lean_bin"] is None:
            parser.error("--delta-archive requires --lean-bin")
        with TemporaryDirectory(prefix="adaptive-induction-") as tmp, ThreadPoolExecutor(1) as pool:
            future = pool.submit(verify.delta_proof, delta, Path(tmp) / "proof", result["lean_bin"],
                                 induction=True)
            report = qualify(**result)
            report["induction"] = future.result()
        report["shared_core"] = shared_core(result["machine"], delta, report["induction"]["delta_core"])
    else:
        report = qualify(**result)
    print(json.dumps(report, indent=2, sort_keys=True))
    timing = report["timing"]
    studies = timing["archives"].values() if "archives" in timing else [timing]
    if gate and any(run["missed"] for study in studies for run in study["runs"].values()):
        raise SystemExit(2)


if __name__ == "__main__":
    main()
