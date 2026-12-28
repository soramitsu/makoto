"""Verify the released Norito library against its canonical Core and retained native entry table."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from core_verify import SELECTED
from release.call_graph import check as check_graph
from release import normal_effects
from release.normal_effects import check_encoder, generated_routines
from release.control_bounds import width_progress as check_width_progress
from release.crc64_progress import check_span as crc64_wrapper
from crc64_machine import check as check_crc64
from flow import run as check_flow
from macho import Image, proof_inventory, require
from norito import PACKAGE, ROOT, build, command, parse_source_verification, sha, snapshot_source, write_json
from saniwa.verify import SPAN_DOMAIN, counterexamples, native_evidence, span_controls

def build_release(work, compiler, ofuda, artifact, candidate, *, package=PACKAGE):
    # Both modes use the same signed Core and retained Core-to-native entry table.
    core, meta = build(work, compiler, ofuda, artifact, package=package, release=True)
    if candidate is not None:
        require(candidate.read_bytes() == (work / "library.dylib").read_bytes(),
                "release image differs from reproduced candidate")
    meta["lowering"] = "release"
    write_json(work / "build.json", meta)
    return core, meta


def verification_sources():
    from native_suite import checker_sources, proof_sources

    # Capture the inputs of this verifier. Standalone verification experiments
    # can run in the same directory without changing these proof obligations.
    stems = {"normal_effects", "guards", "benchmark", "benchmark_equivalence",
             "prevalidated", "verify", "crc64_progress", "CrcSpan", "FieldRelease",
             "fields", "encoder_span_result", "control_bounds", "ControlBounds", "acyclic_progress", "progress",
             "array_read_progress", "span_writer_result", "string_results", "checksum_domains"}
    files = [path for path in (HERE / "release").iterdir()
             if path.suffix in {".py", ".inc", ".lean", ".sh"} and
             (path.name.split(".")[0] in stems or path.name.startswith(("container", "call_graph", "streaming_")))]
    # The container pass calls the prefix and array lifts through their
    # shared hosts. Include the active Makoto sources and Lean templates.
    for package in ("array_plans", "prefix_paths", "prefix_writers", "reader_domains", "reader_calls", "span_paths",
                    "bench", "encoder", "equivalence", "signed", "effect_groups", "progress_goals",
                    "writer_trace", "writer_source", "call_rank", "crc_schedule", "crc_rank", "crc_bindings"):
        files.extend(checker_sources(HERE / "release" / package))
    files.extend(HERE / "release" / path for path in
                 ("prefix_paths/bounds.lean.inc", "span_paths/container.lean.inc",
                  "writer_trace/controls.json", "crc_bindings/span.lean.inc", "crc_rank/Legacy.lean.inc", "crc_rank/RankBase.lean.inc",
                  "crc_schedule/blocks.json", "crc_schedule/contracts.json",
                  "benchmark_core.sh", "encoder_contracts.sh", "encoder/drive.sh", "encoder/engines.py",
                  "equivalence/observations.py"))
    benchmark = ROOT / "examples/norito/benchmark"
    files.extend(checker_sources(benchmark / "reference"))
    files.extend((benchmark / "rust_reference.sh", benchmark / "rust_reference.py"))
    files.append(ROOT / "crates/saniwa/examples/norito_call_graph.rs")
    return proof_sources() | {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in files}


def run(args, stage):
    receipt = getattr(args, "replay_effects", None)
    inputs = normal_effects.proof_directory(receipt, json.loads(receipt.read_bytes())) if receipt else None
    with normal_effects.witnesses_from(inputs):
        return qualify(args, stage)


def qualify(args, stage):
    rules = verification_sources()
    certfile, artifact = snapshot_source(stage / "source", args.ofuda, args.artifact)
    core, meta = build_release(stage / "build", args.compiler, certfile, artifact, args.image, package=args.package)
    replay_effects = getattr(args, "replay_effects", None)
    if replay_effects:
        prior = json.loads(replay_effects.read_bytes())
        require(prior["image_sha256"] == meta["image_sha256"] and
                prior["core_sha256"] == sha((stage/"build/library.core.json").read_bytes()),
                "normal effect replay belongs to a different release")
    previous = normal_effects.proof_directory(replay_effects,prior) if replay_effects else None
    scalar_replay = args.replay_scalar or (previous/"core/core-results.json" if previous else None)
    encoder_replay = args.replay_encoder or (previous/"encoder/core-results.json" if previous else None)
    imagefile = stage / "build/library.dylib"
    corefile = stage / "build/library.core.json"
    with (stage / "source-replay.log").open("wb") as log:
        command(
            [args.kamotsu, "--package", args.package, "verify", certfile, artifact, *args.review_flags],
            cwd=ROOT,
            stdout=log,
            stderr=subprocess.STDOUT,
            env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")),
        )
    certificate = json.loads(certfile.read_bytes())
    require(
        not any(certificate["capabilities"].values()), "release Unit proofs require a capability-free source"
    )
    with ThreadPoolExecutor(max_workers=3) as pool:
        graph_future = pool.submit(check_graph, imagefile, stage / "call-graph", args.replay_call_graph)
        flow_future = pool.submit(check_flow, imagefile, stage / "flow")
        a2_future = pool.submit(
            native_evidence, imagefile, artifact, certfile, stage / "saniwa", args.replay_native_a2
        )
        guards_future = pool.submit(
            native_evidence, imagefile, artifact, certfile, stage / "saniwa-guards", args.replay_guard_a2, guards=True
        )
        extra_futures = {
            family: pool.submit(native_evidence, imagefile, artifact, certfile, stage / ("saniwa-" + family),
                                getattr(args, "replay_" + family + "_a2", None), **{family: True})
            for family in ("widths", "loops", "padding", "tails", "spans")
        }
        with (stage / "scalar.log").open("wb") as log:
            scalar = normal_effects.check_scalar(imagefile, corefile, stage/"scalar", scalar_replay, log)
        helper = check_crc64(imagefile, "_mk_crc64_xz_copy", True)
        wrapper = crc64_wrapper(Image(imagefile), core, helper, stage / "crc64-wrapper")
        definitions = stage / "PackageDefs.lean"
        contract = json.loads(command(
            [HERE / "crc64_contract.sh", "--package", args.package, "--retain-definitions", definitions],
            stdout=subprocess.PIPE,
        ).stdout)
        require(contract["ofuda_definitions"] == certificate["definitions"], "wrong CRC64 Core definitions")
        flow, (_, a2), (_, guards) = flow_future.result(), a2_future.result(), guards_future.result()
        additional = {family: job.result()[1] for family, job in extra_futures.items()}
    bundles = [a2, guards, *additional.values()]
    require(
        all(check["image_sha256"] == meta["image_sha256"] for check in [flow, scalar, helper, *bundles]),
        "release proofs refer to different images",
    )
    require(
        all(bundle["source_certificate"] == meta["source_certificate"]
            and bundle["core_sha256"] == sha(artifact.read_bytes()) for bundle in bundles)
        and scalar["core_sha256"] == sha(corefile.read_bytes()),
        "release source identities differ",
    )
    guards["rejected_changes"] = counterexamples("guards", imagefile, artifact, stage / "guard-mutations")
    controls = {
        "scalar_entries": counterexamples("entry", imagefile, artifact, stage / "entry-mutations"),
        "widths_and_loops": counterexamples("widths", imagefile, artifact, stage / "width-mutations"),
        "tails": counterexamples("tails", imagefile, artifact, stage / "tail-mutations"),
        "padding": counterexamples("padding", imagefile, artifact, stage / "padding-mutations"),
    }
    span_bundle = additional["spans"]
    span_bundle["scope"] = SPAN_DOMAIN
    controls["spans"] = span_controls(imagefile,artifact,certfile,stage/"saniwa-spans/native.a2.json",
                                     span_bundle,stage/"span-mutations")
    require({row["name"] for row in scalar["entries"]} == SELECTED, "incomplete release scalar checks")
    graph = graph_future.result()
    require(graph["image_sha256"] == meta["image_sha256"] and graph["routines"] == len(flow["routines"])
            and graph["instructions"] == sum(row["reachable"] for row in flow["routines"]),
            "control-flow and Saniwa call-graph proofs cover different code")
    image = Image(imagefile)
    encoder = check_encoder(imagefile, corefile, stage / "encoder", encoder_replay)
    require(encoder["image_sha256"] == meta["image_sha256"] and encoder["core_sha256"] == scalar["core_sha256"],
            "release encoder proofs refer to different inputs")
    progress = check_width_progress(image, core, stage / "progress")
    require(progress["image_sha256"] == meta["image_sha256"], "loop bounds refer to another image")
    command(["sh", ROOT / "formal/lean/audit/check_norito_crc16.sh", "--package", args.package], cwd=ROOT)
    groups = {
        "core": scalar["entries"],
        "encoder": encoder["entries"],
        "saniwa-a2": [{"name": n} for n in a2["entries"] if n != "_norito_generated_main"],
        "crc64": [wrapper],
    }
    # These two families prove complete entry effects. The local loop-transition
    # certificates are recorded separately from whole-entry return evidence.
    for family in ("widths", "padding"):
        groups["saniwa-a2"].extend({"name": name, "bundle": family} for name in additional[family]["entries"])
    for name, produce in normal_effects.leaf_producers(image,core,stage,imagefile,corefile,definitions).items():
        groups[name] = produce()
    normal_effects.dependent_groups(image,core,stage,groups,previous/"containers/reader-domains/domains.json" if previous else None)
    prior_effects = normal_effects.compare_replay(image,corefile,replay_effects,groups) if previous else None
    evidence, callees = proof_inventory(image, core, groups)
    native_returns = {name for name, rows in evidence.items() if rows}
    write_json(stage / "entry-proofs.json", evidence)
    names = {f["name"]["module"] + "::" + f["name"]["name"] for f in core["fns"] if f["intrinsic"] is None}
    require(native_returns <= names, "unknown release function")
    require(set(callees) == names, "missing linked entry in call inventory")
    linked = {name: sorted(set(targets)-native_returns) for name,targets in callees.items()}
    write_json(stage / "linked-callees.json", callees)
    if args.require_entries:
        require(native_returns == names, "missing release proofs: " + ", ".join(sorted(names-native_returns)))
    helpers = generated_routines(image, core, helper, a2, groups["literals"])
    proved_helpers = {row["symbol"] for row in helpers}
    for rows in evidence.values():
        for row in rows:
            require(proved_helpers.issuperset(row.get("requires_helpers", [])), "unproved compiler helper")
    require(rules == verification_sources(), "proof rules changed during release verification")
    write_json(stage / "verification-sources.json", rules)
    write_json(stage / "flow.json", flow)
    return {
        "build": meta,
        "source_obligations": certificate["summary"],
        "normal_effect_replay_sha256": prior_effects,
        "native_a2": a2,
        "native_guard_a2": guards,
        **{"native_" + family + "_a2": bundle for family, bundle in additional.items()},
        "native_a2_mutations": controls,
        "call_graph_a2": graph,
        "compiler_generated_routines": helpers,
        "verification_sources_sha256": sha(json.dumps(rules,sort_keys=True).encode()),
        "all_core_entries_checked": native_returns == names,
        "unproved_linked_callees": {n: missing for n,missing in linked.items() if missing},
        "normal_return_entries": sorted(native_returns),
        "width_loop_progress": progress["entries"],
        "remaining_core_entries": sorted(names - native_returns),
        "crc64_helper": helper,
        "crc64_wrapper": wrapper,
        "crc64_core": contract,
        "control_and_stack": {
            "routines": len(flow["routines"]),
            "checked_instructions": sum(r["reachable"] for r in flow["routines"]),
            "max_internal_stack_bytes": max(r["max_internal_stack_bytes"] for r in flow["routines"]),
            "max_nested_internal_calls": max(r["max_nested_internal_calls"] for r in flow["routines"]),
            "imports": sorted(flow["imports"].values()),
        },
        "whole_package_functional_refinement": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--image", type=Path, help="require this presented release image to reproduce byte for byte"
    )
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/makotoc")
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--package", type=Path, default=PACKAGE, help="Norito checkout and its declared dependencies")
    parser.add_argument("--ofuda", type=Path, help="defaults to target/release/norito.ofuda in the selected package")
    parser.add_argument("--artifact", type=Path, help="defaults to target/release/norito in the selected package")
    parser.add_argument("--require-entries", action="store_true", help="require return and effect proofs for every release Core entry")
    parser.add_argument("--replay-call-graph", type=Path, help="Saniwa whole-image control-transfer bundle")
    parser.add_argument("--replay-encoder", type=Path, help="release encoder proof manifest")
    parser.add_argument("--replay-effects", type=Path, help="recheck native normal-effect receipts on the reproduced signed image")
    parser.add_argument("--replay-scalar", type=Path, help="previous release-mode scalar proof manifest")
    parser.add_argument("--replay-guard-a2", type=Path, help="Saniwa protected return versus fatal branch evidence")
    for family in ("widths", "loops", "padding", "tails", "spans"):
        parser.add_argument(f"--replay-{family}-a2", type=Path, help=f"recheck the portable {family} bundle")
    parser.add_argument("--replay-native-a2", type=Path, help="previous release-mode native A2 bundle")
    args = parse_source_verification(parser)
    args.ofuda = args.ofuda or args.package / "target/release/norito.ofuda"
    args.artifact = args.artifact or args.package / "target/release/norito"
    for key, v in vars(args).copy().items():
        if isinstance(v, Path):
            setattr(args, key, v.resolve())
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out, prefix=".checking-") as tmp:
        stage = Path(tmp) / "proofs"
        stage.mkdir()
        report = run(args, stage)
        complete = Path(tempfile.mkdtemp(dir=args.out, prefix="proofs-"))
        report["proof_directory"] = complete.name
        write_json(stage / "release.json", report)
        stage.replace(complete)
        write_json(args.out / "release.json", report)
    print(f"Accepted release normal-return proofs for {len(report['normal_return_entries'])} Core entries")
