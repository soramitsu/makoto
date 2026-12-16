"""Replay interprocedural loan, progress and stack-check proofs for one release library."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import PACKAGE, ROOT, command, parse_source_verification, sha, snapshot_source, write_json
from release import (
    checksum_domains, checksum_domains_fixtures, composition_guards, compose_sha, compose_sha_final_domains,
    compose_sha_loops, control_bounds, fixture_domains, forward_domains, frame_domains,
    guards, literal_domains, memory_domains, stack_probes, text_fixture_domains, text_imports,
)
from release.composition_source import bind_revision_receipt, bind_source
from release.containers import run as check_containers
from release.verify import build_release, verification_sources


def inventory(image, core):
    names = {pc: image.function(pc)[0] for pc in image.starts}
    for index, (pc, _) in image.core_entries(core).items():
        name = core["fns"][index]["name"]
        names[pc] = name["module"] + "::" + name["name"]
    imports, probes = linkage(image)
    calls = {}
    external = {}
    for start, caller in names.items():
        body = image._function_bytes(start)
        for index, word in enumerate(words(body)):
            if word >> 26 not in (5, 37):
                continue
            pc = start + index * 4
            target = pc + 4 * signed(word % (1 << 26), 26)
            if not (word >> 31 or not start <= target < start + len(body)):
                continue
            if target in names:
                table, name = calls, names[target]
            elif target in imports:
                table, name = external, imports[target]
            else:
                raise ValueError(f"unknown transfer from {pc:#x} to {target:#x}")
            table[pc] = {"caller": caller, "callee": name, "pc": pc, "target": target,
                         "transfer": "BL" if word >> 31 else "B", "evidence": []}
    return names, calls, external, probes


def annotate(calls, row, family, outcome="domain proved", *, record):
    address = row["pc"] if "pc" in row else row["address"]
    require(address in calls, f"{family} refers to a missing transfer at {address:#x}")
    call = calls[address]
    for key in ("caller", "callee", "target"):
        require(call[key] == row[key], f"{family} disagrees on {key} at {address:#x}")
    require(all(other["outcome"] == outcome for other in call["evidence"]), "inconsistent reachability evidence")
    call["evidence"].append({"proof": family, "outcome": outcome, "checker_record": record})


def checked_outcome(row):
    for key in ("outcome", "status", "admitted"):
        if key in row and row[key].startswith("unreachable"):
            return "unreachable on admitted domain"
    return "domain proved"


def collect(image, core, checks):
    names, calls, external, probe_pcs = inventory(image, core)
    families = (
        (calls, "readers", "sites", "reader ABI and span"),
        (calls, "fixtures", "sites", "closed fixture ABI and loans"),
        (calls, "frame_fixtures", "sites", "closed frame fixture loans"),
        (calls, "sha", "sites", "SHA state and block loans"),
        (calls, "sha_final", "sites", "SHA digest and finalize loans"),
        (calls, "forward", "sites", "writer descriptor forwarding"),
        (calls, "frame", "sites", "public frame loans"),
        (calls, "literal", "sites", "literal length and cache loans"),
        (calls, "text", "internal_sites", "text and UTF-8 spans"),
        (calls, "text_fixtures", "sites", "closed text validation and private storage"),
        (external, "frame", "memory_imports", "public frame memory operands"),
        (external, "literal", "memory_imports", "private literal copy operands"),
        (external, "text", "memory_sites", "text and UTF-8 memory operands"),
        (external, "text_fixtures", "memory_sites", "closed text fixture copy"),
        (external, "memory", "sites", "payload, text and SHA memory operands"),
    )
    for table, check, key, family in families:
        for index, row in enumerate(checks[check][key]):
            annotate(table, row, family, checked_outcome(row), record=[check, key, index])
    crc = checks["crc"]
    for index, row in enumerate(crc["sites"]):
        outcome = "unreachable on admitted domain" if row["effect"] == "unreachable on closed path" else "domain proved"
        site = dict(row, caller="frame::"+row["caller"], target=crc["target"], callee=names[crc["target"]])
        annotate(calls, site, "CRC64 source and destination", outcome, record=["crc", "sites", index])
    guard = checks["guards"]
    for index, row in enumerate(guard["sites"]):
        require(image.function(row["start"])[0] == row["symbol"], "guard evidence names another symbol")
        site = dict(pc=row["failure"], caller=names[row["start"]], target=guard["failure_stub"], callee="___stack_chk_fail")
        annotate(external, site, "stack canary comparison and Darwin failure exit", "guard mismatch",
                 record=["guards", "sites", index])
    probes = checks["probes"]["sites"]
    require(len(probes) == len(probe_pcs) and {r["pc"] for r in probes} == probe_pcs, "incomplete Darwin stack probe evidence")
    for row in probes:
        require(max(pc for pc in names if pc <= row["pc"]) == row["caller_start"] and
                row["target"] == "___chkstk_darwin", "wrong Darwin stack probe binding")
    for table in (calls, external):
        for pc, row in table.items():
            require(row["evidence"], f"no call-site proof for {row['caller']} -> {row['callee']} at {pc:#x}")
    return ([calls[k] for k in sorted(calls)], [external[k] for k in sorted(external)],
            [dict(row, caller=names[row["caller_start"]], checker_record=["probes", "sites", i])
             for i, row in enumerate(probes)])


def outcomes(sites):
    counts = {}
    for row in sites:
        outcome = row["evidence"][0]["outcome"]
        counts[outcome] = counts.get(outcome, 0) + 1
    return counts


def rules():
    stems = {
        "compose_sha", "compose_sha_final_domains", "compose_sha_loops", "control_bounds",
        "ControlBounds", "checksum_domains", "checksum_domains_fixtures", "fixture_domains",
        "forward_domains", "frame_domains", "guards", "literal_domains", "memory_domains",
        "stack_probes", "text_fixture_domains", "text_imports", "composition", "composition_source",
        "core_equivalence", "composition_guards",
    }
    files = [p for p in HERE.iterdir() if p.name.partition(".")[0] in stems and
             p.suffix in {".py", ".inc", ".lean"}]
    return verification_sources() | {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in files}


def compose_results(image, core, checked, out):
    """Enumerate this linked image's transfers and bind every site to a checked caller domain."""
    digest = sha(image.data)
    require(all(report["image_sha256"] == digest for report in checked.values()), "mixed proof images")
    canonical = sha(json.dumps(core, sort_keys=True, separators=(",", ":")).encode())
    for report in checked.values():
        for key in ("canonical_json_sha256", "sorted_core_json_sha256"):
            require(key not in report or report[key] == canonical, "call-site reports name a different Core")
    sites, external, probes = collect(image, core, checked)
    out.mkdir(parents=True, exist_ok=True)
    write_json(out / "calls.json", sites)
    write_json(out / "imports.json", {"direct": external, "indirect_stack_probes": probes})
    return {
        "image_sha256": digest,
        "internal_transfers": len(sites),
        "internal_transfers_with_evidence": sum(bool(row["evidence"]) for row in sites),
        "internal_transfers_without_site_evidence": [],
        "all_internal_transfer_sites_checked": True,
        "internal_transfer_outcomes": outcomes(sites),
        "all_import_sites_checked": True,
        "direct_import_transfers": len(external),
        "direct_import_outcomes": outcomes(external),
        "darwin_imports": sorted({r["callee"] for r in external}),
        "darwin_stack_probes": len(probes),
        "sha_loop_sites_with_progress": len(checked["sha_loops"]["sites"]),
        "stack_failure_sites": checked["guards"]["failure_calls"],
        "transitive_core_instruction_bounds": checked["bounds"]["transitive"]["core_entries"],
        "local_core_instruction_bounds": checked["bounds"]["local"]["core_entries"],
        "call_inventory_sha256": sha((out / "calls.json").read_bytes()),
        "import_inventory_sha256": sha((out / "imports.json").read_bytes()),
        "proof_domains": {family: {key: value for key, value in report.items() if key in
                                   {"assumptions", "hypotheses", "domain", "scope", "caller_domain", "seed_abi", "projection"}}
                          for family, report in checked.items()},
        "typed_guard_failure_sites_excluded": 0,
        "whole_package_functional_refinement": False,
    }


def index_replays(imagefile, corefile, manifest, out):
    """Collect previously completed standalone domain proofs against the actual Mach-O and Core."""
    core_bytes = corefile.read_bytes()
    core = json.loads(core_bytes)
    files = json.loads(manifest.read_bytes())
    expected = {"guards", "sha", "bounds", "fixtures", "readers", "frame_fixtures", "crc", "forward",
                "frame", "literal", "text", "text_fixtures", "memory", "sha_final", "sha_loops", "probes"}
    require(set(files) == expected | {"source"} or set(files) == expected | {"source", "protected_guards"},
            "incomplete call-site domain checker inventory")

    def read_ref(key, ref):
        raw = (manifest.parent / ref["file"]).read_bytes()
        require(sha(raw) == ref["sha256"], f"{key} domain report changed")
        return raw

    source = files["source"]
    source_files = {"core", "ofuda", "replay"}
    require(set(source) in (source_files, source_files | {"revision_receipt"}), "incomplete source proof binding")
    raw_source = {k: read_ref(k, r) for k, r in source.items()}
    image = Image(imagefile)
    source_binding = bind_source(image, core_bytes, raw_source["core"], raw_source["ofuda"], raw_source["replay"])
    if "revision_receipt" in raw_source:
        source_binding["revision_qualification"] = bind_revision_receipt(
            source_binding, raw_source["ofuda"], raw_source["replay"], raw_source["revision_receipt"],
            {k: (manifest.parent / path).resolve() for k, path in source["revision_receipt"]["repositories"].items()})
    checked = {}
    for family in sorted(expected):
        raw = read_ref(family, files[family])
        report = json.loads(raw)
        require("core_sha256" not in report or report["core_sha256"] == sha(core_bytes),
                f"{family} domain report names a different Core")
        checked[family] = report
    result = compose_results(image, core, checked, out)
    result["source_binding"] = source_binding
    if "protected_guards" in files:
        protection = files["protected_guards"]
        require(set(protection) == composition_guards.FAMILIES, "incomplete protected guard evidence")
        reports = {k: json.loads(read_ref(k, r)) for k, r in protection.items()}
        folders = {k: (manifest.parent / r["file"]).resolve().parent for k, r in protection.items()}
        control = (manifest.parent / files["bounds"]["file"]).resolve().parent
        names, _, imports, _ = inventory(image, core)
        protected = composition_guards.join(image, core, checked["guards"], names, imports.values(),
                                             reports, folders, protection["normal"]["sha256"], control,
                                             out / "protected-guards")
        result["protected_guards"] = protected
        result["typed_guard_failure_sites_excluded"] = protected["excluded_import_calls"]

    result.update(core_sha256=sha(core_bytes), check_manifest_sha256=sha(manifest.read_bytes()),
                  check_manifest=os.path.relpath(manifest, out),
                  derivation="site inventory over previously replayed same-image domain proofs")
    write_json(out / "composition.json", result)
    return result


def run(args, stage):
    before = rules()
    source = args.library / "source"
    ofuda, artifact = snapshot_source(stage / "source", source / "norito.ofuda", source / "norito.core")
    core, build = build_release(stage / "build", args.compiler, ofuda, artifact, args.library / "build/library.dylib",
                                package=args.package)
    imagefile = stage / "build/library.dylib"
    corefile = stage / "build/library.core.json"
    image = Image(imagefile)
    replay = args.replay

    def source_replay():
        with (stage / "source-replay.log").open("wb") as log:
            command([args.kamotsu, "--message-format", "json", "--package", args.package, "verify", ofuda, artifact, *args.review_flags], cwd=ROOT,
                    stdout=log, stderr=log, env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")))

    def readers():
        check_containers(image, core, stage / "containers", {"simdutf8::valid_utf8"},
                         replay / "containers/reader-domains/domains.json" if replay else None)
        return json.loads((stage / "containers/reader-domains/domains.json").read_bytes())

    with ThreadPoolExecutor(max_workers=3) as pool:
        certificate = pool.submit(source_replay)
        work = {
            "guards": pool.submit(guards.run, image, stage / "guards"),
            "sha": pool.submit(compose_sha.run, image, core, stage / "sha"),
            "bounds": pool.submit(control_bounds.prove, image, core, stage / "bounds",
                                  replay / "bounds/bounds.json" if replay else None),
            "fixtures": pool.submit(fixture_domains.run, image, core, stage / "fixtures"),
            "readers": pool.submit(readers),
            "frame_fixtures": pool.submit(checksum_domains_fixtures.run, imagefile, corefile, stage / "frame-fixtures",
                                          replay / "frame-fixtures/fixture-domains.json" if replay else None),
            "crc": pool.submit(checksum_domains.run, imagefile, corefile, stage / "crc", replay / "crc" if replay else None),
            "forward": pool.submit(forward_domains.run, imagefile, corefile, stage / "forward",
                                   replay / "forward/domains.json" if replay else None),
            "frame": pool.submit(frame_domains.run, image, core, stage / "frame", replay / "frame" if replay else None),
            "literal": pool.submit(literal_domains.run, image, core, stage / "literal", replay / "literal" if replay else None),
            "text": pool.submit(text_imports.run, image, core, stage / "text"),
            "text_fixtures": pool.submit(text_fixture_domains.run, image, core, stage / "text-fixtures"),
            "memory": pool.submit(memory_domains.run, imagefile, corefile, stage / "memory",
                                  replay / "memory/memory-domains.json" if replay else None),
            "sha_final": pool.submit(compose_sha_final_domains.run, image, core, stage / "sha-final"),
            "sha_loops": pool.submit(compose_sha_loops.run, image, core, stage / "sha-loops"),
        }
        certificate.result()
        checked = {name: task.result() for name, task in work.items()}
    checked["probes"] = stack_probes.run(image, checked["guards"], stage / "probes")
    report = compose_results(image, core, checked, stage)
    report["source_binding"] = bind_source(image, corefile.read_bytes(), artifact.read_bytes(), ofuda.read_bytes(),
                                            (stage / "source-replay.log").read_bytes())
    require(report["image_sha256"] == build["image_sha256"], "proofs differ from linked build")
    require(rules() == before, "proof sources changed during interprocedural verification")
    write_json(stage / "verification-sources.json", before)
    report.update(build=build, source_obligations=json.loads(ofuda.read_bytes())["summary"],
                  rules_sha256=sha(json.dumps(before, sort_keys=True).encode()))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--index-replays", type=Path, help="index completed proof reports in a path-and-digest manifest")
    mode.add_argument("--library", type=Path, help="proof directory containing source/ and build/")
    parser.add_argument("--image", type=Path, help="linked Mach-O for a domain index")
    parser.add_argument("--core", type=Path, help="Core JSON for that linked image")
    parser.add_argument("--package", type=Path, default=PACKAGE, help="Norito checkout used for the source certificate")
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/makotoc")
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--replay", type=Path, help="regenerate site goals and replay archived solver refutations")
    args = parse_source_verification(parser)
    for name, value in vars(args).copy().items():
        if isinstance(value, Path):
            setattr(args, name, value.resolve())
    args.out.mkdir(parents=True, exist_ok=True)
    if args.index_replays:
        if not args.image or not args.core or args.replay:
            parser.error("--index-replays requires --image and --core; --replay is for fresh proofs")
        report = index_replays(args.image, args.core, args.index_replays, args.out)
    else:
        if args.image or args.core:
            parser.error("--image and --core require --index-replays")
        with tempfile.TemporaryDirectory(dir=args.out, prefix=".checking-") as temporary:
            stage = Path(temporary) / "proofs"
            stage.mkdir()
            report = run(args, stage)
            archive = Path(tempfile.mkdtemp(dir=args.out, prefix="proofs-"))
            report["proof_directory"] = archive.name
            write_json(stage / "composition.json", report)
            stage.replace(archive)
            write_json(args.out / "composition.json", report)
    print(f"Checked call-site evidence for {report['internal_transfers_with_evidence']} of "
          f"{report['internal_transfers']} linked internal transfers")
