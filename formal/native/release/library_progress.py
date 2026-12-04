"""Check native progress and list the remaining entry-to-exit obligations in the release library."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require
from norito import sha, write_json
import sha_test_entries
from release import (
    acyclic_progress,
    acyclic_progress_domains,
    array_read_progress,
    array_write_progress,
    encoder_array_progress,
    bulk_progress,
    compose_sha_final_domains,
    containers,
    control_bounds,
    copy_progress,
    crc16_progress,
    crc64_progress,
    empty_progress,
    encoder_seal_progress,
    failure_flow,
    failure_guard_contracts,
    field_progress,
    field_wrapper_progress,
    frame_seal_progress,
    linked_guards,
    link_register,
    link_pairs,
    call_frames,
    physical_returns,
    literal_format_progress,
    literal_fixture_progress,
    frame_open_progress,
    frame_fixture_progress,
    literal_parse_progress,
    finalize_progress,
    fixture_domains,
    guard_package,
    header_progress,
    progress,
    scalar_progress,
    sha512_final_progress,
    sha_closed_progress,
    sha_entry_progress,
    sha_fixture_progress,
    sha_stream_bounds,
    streaming_header,
    streaming_range,
    text_assign_progress,
    text_fixture_progress,
    utf8_progress_complete,
    utf8_words_progress,
    writer_progress,
    writer_progress_guards,
)
from release.core_equivalence import compare_core

FAMILIES = {"literal_fixtures", "literal_format", "frame_fixtures", "literal_parse", "text_fixture", "frame_write", "frame_open", "utf8_words", "frame_seal", "encoder_seal", "sha_closed", "text_assign", "field_wrapper", "array_read", "array_write", "encoder_array", "sha_fixtures", "header", "sha512_final", "sha512_digest", "field", "empty", "writer_fixtures", "writers", "bulk", "acyclic", "copies", "bounds", "scalars", "sha", "sha_entries", "sha_finalizer", "crc64", "crc16", "utf8", "widths"}


def coverage(image, core, checked, *, partial=False):
    """Index successful checker results against the entry table of the same linked image."""

    names = {
        "::".join(core["fns"][i]["name"][k] for k in ("module", "name")): pc
        for i, (pc, _) in image.core_entries(core).items()
    }
    expected = set(FAMILIES)
    if "frame::extend_crc_range" in names:
        expected.update(("streaming_header", "streaming_range"))
    require(checked and checked.keys() <= expected, "unknown or empty native progress family inventory")
    require(partial or checked.keys() == expected, "incomplete native progress family inventory")
    internal = {image.function(pc)[0]: pc for pc in image.starts if pc not in names.values()}
    all_names = names | internal
    require(len(all_names) == len(image.starts), "native entries do not have unique identities")
    digest = sha(image.data)
    require(all(r["image_sha256"] == digest for r in checked.values()), "mixed native progress proofs")
    complete = {}

    def add(name, method, address=None, bound=None):
        require(name in all_names and (address is None or all_names[name] == address),
                f"misbound execution proof for {name}")
        evidence = {"family": method}
        if bound is not None:
            evidence["instruction_bound_including_ret_or_terminal_exit"] = bound
        complete.setdefault(name, []).append(evidence)

    for name, cost in checked.get("bounds", {}).get("transitive", {}).get("entry_bounds", {}).items():
        add(name, "whole-call-chain rank", bound=cost)
    for key, label, cost in (("scalars","bounded symbolic return paths","instruction_bound_including_ret"),
                             ("bulk","prefix and copy loop ranks in the span and text writer","instruction_bound_including_ret"),
                             ("sha_closed","inline SHA fixture loops and all called finalizers","instruction_bound_including_ret"),
                             ("sha_fixtures","closed SHA digest fixture and every internal call","instruction_bound_including_ret"),
                             ("header","complete header writer including word writes","instruction_bound_including_ret"),
                             ("field","field backpatch through its checked return","instruction_bound_including_ret"),
                             ("field_wrapper","encoder backpatch including its payload call","instruction_bound_including_ret"),
                             ("text_assign","owned Text assignment including UTF-8 validation","instruction_bound_including_ret"),
                             ("empty","zero-fill countdown and checked stack epilogue","instruction_bound_including_ret"),
                             ("copies","disjoint slice copy return paths","instruction_bound_including_ret"),
                             ("sha","SHA compression rounds","instructions_including_ret"),
                             ("widths","compact width","max_instructions_including_ret")):
        for name, row in checked.get(key, {}).get("entries", {}).items():
            add(name, label, row["pc"] if "pc" in row else row["address"], row[cost])
    for name, row in checked.get("crc16", {}).get("entries", {}).items():
        add(name, "CRC16 control flow", row["address"])
    if array := checked.get("array_read"):
        add(array["entry"], "fixed, compact and dense array reader", array["pc"], array["uniform"])
    if array := checked.get("array_write"):
        add(array["entry"], "fixed, compact and dense array writer", array["pc"], array["instruction_bound"])
    if text_fixture := checked.get("text_fixture"):
        add(text_fixture["entry"], "closed owned Text fixture including both validators and writes",
            text_fixture["pc"], text_fixture["whole_instruction_bound"])
    if encoder_array := checked.get("encoder_array"):
        add(encoder_array["entry"], "array encoder including the payload writer", encoder_array["pc"],
            encoder_array["instruction_bound"])
    for name, row in checked.get("literal_fixtures", {}).get("entries", {}).items():
        add(name, "closed literal fixture through its checked native calls and guard", row["pc"])
    for name, row in checked.get("frame_fixtures", {}).get("entries", {}).items():
        add(name, "closed frame fixture with concrete callee arguments and return",row["pc"])
    for key, label in (("literal_parse", "literal tag comparison, UTF-8 and CRC16 through return"),
                       ("frame_open", "complete frame read including actual padding bytes, header and CRC"),
                       ("frame_write", "complete frame write through disjoint copy and CRC"),
                       ("frame_seal", "in-place frame seal through CRC and header writes"),
                       ("encoder_seal", "encoder seal including its linked frame callee")):
        if receipt := checked.get(key):
            add(receipt["entry"], label, receipt["pc"])
    if crc := checked.get("crc64"):
        add(crc["entry"], "CRC64 slice wrapper and helper", crc["entry_address"])
        add(crc["helper"], "CRC64 hardware helper", crc["address"])
    for name, row in checked.get("literal_format", {}).get("entries", {}).items():
        add(name, "literal formatter cache paths through both validators and prefix CRC", row["pc"])
    if scan := checked.get("utf8_words"):
        extent = scan["linear_bound"]
        add(scan["name"], "private SIMD scanner through native vector and scalar returns", scan["start"],
            extent["scale"] * (2**64-1) + extent["constant"])
    if utf8 := checked.get("utf8"):
        require(set(utf8["entries"]) == {utf8["name"], "payload::valid_utf8"}, "missing UTF-8 entry")
        add(utf8["name"], "UTF-8 vector and scalar control flow", utf8["start"])
        add("payload::valid_utf8", "UTF-8 caller and validator", utf8["payload_start"])
    for family, label in (("sha_finalizer", "SHA-256"), ("sha512_final", "SHA-512")):
        if finalizer := checked.get(family):
            add(finalizer["entry"], label + " finalizer including compression calls", finalizer["pc"],
                finalizer["complete_instruction_bound"])
    for name, row in checked.get("sha512_digest", {}).get("entries", {}).items():
        add(name, "SHA-512 digest including ingestion and finalization calls", row["pc"],
            row["inclusive_u64_instruction_bound"])
    for name, row in checked.get("sha_entries", {}).get("entries", {}).items():
        add(name, "complete SHA caller including ingestion and finalization calls", row["pc"],
            row["inclusive_u64_instruction_bound"])

    if prefix := checked.get("acyclic", {}).get("prefix_control"):
        add("payload::get_prefix", "compact reader loop and fixed-width return", prefix["start"], prefix["bound"])
    for row in checked.get("acyclic", {}).get("entries", []):
        add(row["name"], "reader call chain including prefix and UTF-8 callees", row["start"],
            row["instruction_budget"])

    for row in checked.get("writer_fixtures", {}).get("entries", []):
        add(row["name"], "writer fixture including calls and checked canary return", row["start"],
            row["instruction_budget"])
    for row in checked.get("writers", {}).get("entries", []):
        add(row["name"], "writer call chain including bulk and UTF-8 callees", row["start"],
            row["instruction_budget"])

    for name, row in checked.get("streaming_header", {}).get("entries", {}).items():
        add("frame::" + name, "bounded streaming header and native word reads", row["entry"], row["bound"])
    if crc_range := checked.get("streaming_range"):
        add(crc_range["name"], "arbitrary-seed CRC64 range countdown", crc_range["start"])

    local = checked.get("bounds", {}).get("local", {}).get("entry_bounds", {})
    sha_sites = checked.get("sha", {}).get("sites", [])
    require(set(local) <= all_names.keys() and all(s["caller"] in names for s in sha_sites),
            "unbound partial progress evidence")
    missing_core = sorted(names.keys() - complete.keys())
    missing_generated = sorted(internal.keys() - complete.keys())
    if not partial:
        require(not (missing_core or missing_generated),
                "missing whole-entry progress proof for " + ", ".join(missing_core + missing_generated))
    return {
        "image_sha256": digest,
        "proof_families_checked": sorted(checked), "proof_families_pending": sorted(expected - checked.keys()),
        "whole_package_functional_refinement": False,
        "full_entry_proofs": complete,
        "core_entries": len(names), "core_entries_with_full_progress": len(names.keys() & complete.keys()),
        "core_entries_without_full_progress": missing_core,
        "compiler_generated_entries": len(internal),
        "compiler_generated_entries_with_full_progress": len(internal) - len(missing_generated),
        "compiler_generated_without_full_progress": missing_generated,
        "local_instruction_bounds": local,
        "sha_byte_phases_including_callees": [r["compressor_pc"] for r in sha_sites],
        "domain": "each proof's admitted input, memory, instruction and Darwin ABI conditions",
        "meaning": "full entry proofs include internal callees; local bounds and byte phases are counted separately",
    }


def run(imagefile, corefile, out, scalar_replay=None):
    image = Image(imagefile)
    core_bytes = corefile.read_bytes()
    core = json.loads(core_bytes)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if scalar_replay is not None:
        names = scalar_progress.selected_entries(image, core)
        require(all((scalar_replay / entry[0].replace("::", "-") / "ScalarProgress.lean").is_file()
                    for entry in names), "--replay-scalars requires the per-entry scalar proof directories")
    with tempfile.TemporaryDirectory(dir=out, prefix=".checking-") as temp:
        stage = Path(temp) / "proofs"
        stage.mkdir()
        with ThreadPoolExecutor(max_workers=2) as jobs:
            work = {
                "array_read": jobs.submit(array_read_progress.run, image, core, stage / "array-read"),
                "array_write": jobs.submit(array_write_progress.run, image, core, stage / "array-write"),
                "field": jobs.submit(field_progress.run, image, core, stage / "field"),
                "empty": jobs.submit(empty_progress.run, image, core, stage / "empty"),
                "bulk": jobs.submit(bulk_progress.run, image, core, stage / "bulk"),
                "copies": jobs.submit(copy_progress.run, image, core, stage / "copies"),
                "scalars": jobs.submit(scalar_progress.run, image, core, stage / "scalars", scalar_replay),
                "sha": jobs.submit(sha_stream_bounds.run, image, core, stage / "sha"),
                "crc64": jobs.submit(crc64_progress.run, imagefile, corefile, stage / "crc64"),
                "bounds": jobs.submit(control_bounds.prove, image, core, stage / "bounds"),
                "widths": jobs.submit(progress.run, image, core, stage / "widths"),
                "crc16": jobs.submit(crc16_progress.run, image, core, stage / "crc16"),
                "utf8": jobs.submit(utf8_progress_complete.run, image, core, stage / "utf8"),
            }
            checked = {key: job.result() for key, job in work.items()}
        checked["encoder_array"] = encoder_array_progress.run(image, core, stage / "encoder-array", stage / "array-write")
        checked["utf8_words"] = utf8_words_progress.run(image, core, stage / "utf8-words", stage / "utf8")
        checked["literal_format"] = literal_format_progress.generate(
            image, core, stage / "literal-format", stage / "utf8", stage / "crc16", stage / "bounds"
        )
        checked["header"] = header_progress.run(image, core, stage / "header", stage / "bounds")
        checked["frame_seal"] = frame_seal_progress.run(
            image, core, stage / "frame-seal", stage / "header", stage / "bounds", stage / "crc64"
        )
        checked["frame_write"] = frame_seal_progress.run(
            image, core, stage / "frame-write", stage / "header", stage / "bounds", stage / "crc64", name="write_frame"
        )
        checked["frame_open"] = frame_open_progress.run(image, core, stage / "frame-open", stage / "bounds", stage / "crc64")
        checked["frame_fixtures"] = frame_fixture_progress.run(
            image, core, stage / "frame-fixtures", stage / "frame-write", stage / "header", stage / "bounds", stage / "crc64"
        )
        checked["literal_parse"] = literal_parse_progress.run(
            image, core, stage / "literal-parse", stage / "utf8", stage / "crc16", stage / "bounds"
        )
        checked["encoder_seal"] = encoder_seal_progress.run(
            image, core, stage / "encoder-seal", stage / "frame-seal", stage / "header", stage / "bounds", stage / "crc64"
        )
        checked["field_wrapper"] = field_wrapper_progress.run(image, core, stage / "field-wrapper", stage / "field")
        checked["text_assign"] = text_assign_progress.run(image, core, stage / "text-assign", stage / "utf8", stage / "bounds")
        if any(f["name"] == {"module":"frame","name":"extend_crc_range"} for f in core["fns"]):
            checked["streaming_range"] = streaming_range.run(image, core, stage / "streaming-range")
            checked["streaming_header"] = streaming_header.run(image, core, stage / "streaming-header", stage / "bounds")
        readers = stage / "containers" / "reader-domains"
        containers.run(image, core, stage / "containers", {"simdutf8::valid_utf8"})
        fixture_domains.run(image, core, stage / "fixtures")
        utf8 = stage / "utf8"
        prefix = stage / "scalars" / "payload-get_prefix"
        domains = stage / "reader-progress-domains"
        acyclic_progress_domains.run(image, core, domains, readers=readers, prefix=prefix,
                                    utf8=utf8, vector=utf8 / "vector", scalar=utf8 / "scalar",
                                    bounds=stage / "bounds")
        checked["acyclic"] = acyclic_progress.run(
            image, core, stage / "reader-progress", stage / "bounds", readers, stage / "fixtures",
            domains, [prefix, utf8, utf8 / "vector", utf8 / "scalar"]
        )
        checked["writers"] = writer_progress.run(
            image, core, stage / "writers", bulk=stage / "bulk", utf8=utf8, vector=utf8 / "vector",
            scalar=utf8 / "scalar", control=stage / "bounds", acyclic=stage / "reader-progress"
        )
        guarded = stage / "guard-package"
        guard_run = guard_package.run(image, core, guarded)
        proofs = guarded / guard_run["proof_directory"]
        checked["literal_fixtures"] = literal_fixture_progress.run(
            image, core, stage / "literal-fixture-progress", domains=stage / "fixtures", guard=proofs,
            parse=stage / "literal-parse", formatter=stage / "literal-format", crc=stage / "crc16",
            control=stage / "bounds", utf8=utf8
        )
        checked["text_fixture"] = text_fixture_progress.run(
            image, core, stage / "text-fixture-progress", empty=stage / "empty", bulk=stage / "bulk",
            utf8=utf8, control=stage / "bounds", guards=proofs
        )
        checked["writer_fixtures"] = writer_progress_guards.run(
            image, core, stage / "writer-fixtures", bulk=stage / "bulk", utf8=utf8,
            vector=utf8 / "vector", scalar=utf8 / "scalar", control=stage / "bounds",
            acyclic=stage / "reader-progress", normal=proofs / "normal", reload=proofs / "reload",
            unit=proofs / "units"
        )
        checked["sha_finalizer"] = finalize_progress.prove(
            image, core, stage / "sha", checked["sha"]["entries"]["sha2::compress"]
        )
        checked["sha_entries"] = sha_entry_progress.prove(
            image, core, stage / "sha", checked["sha"], checked["sha_finalizer"]
        )
        final_dir = stage / "sha512-final"
        checked["sha512_final"] = sha512_final_progress.run(image, core, final_dir, stage / "sha")
        domain_dir = stage / "sha-calls"
        compose_sha_final_domains.run(image, core, domain_dir)
        checked["sha_fixtures"] = sha_fixture_progress.run(
            image, core, stage / "sha-fixtures", stage / "sha", domain_dir
        )
        checked["sha512_digest"] = sha_entry_progress.prove_sha512_digest(
            image, core, stage / "sha512-digest", stage / "sha", stage / "sha", final_dir, domain_dir
        )
        fixture_bodies = stage / "sha-fixture-writes"
        available = (set(checked["sha"]["entries"]) | set(checked["sha_entries"]["entries"])
                     | set(checked["sha512_digest"]["entries"])
                     | {checked["sha_finalizer"]["entry"], checked["sha512_final"]["entry"]})
        sha_test_entries.run(image, core, fixture_bodies, available)
        checked["sha_closed"] = sha_closed_progress.run(
            image, core, stage / "sha-closed", stage / "sha", stage / "sha", final_dir,
            stage / "sha512-digest", domain_dir, fixture_bodies
        )
        report = coverage(image, core, checked)
        flow_dir = stage / "failure-flow"
        linked_dir = stage / "linked-guards"
        control = stage / "bounds"
        flow = failure_flow.run(image, flow_dir, control, proofs)
        linked = linked_guards.run(flow_dir, proofs, control, linked_dir)
        typed = failure_guard_contracts.run(flow_dir, linked_dir, proofs, control, stage / "typed-guard-contracts")
        require(flow["entries"] == len(image.starts) and len(typed["entries"]) == linked["guarded_entries"],
                "failure exclusion omitted a linked entry or protected body")
        report["failure_exclusion"] = {
            "entries": flow["entries"], "words": flow["words"], "guarded_entries": linked["guarded_entries"],
            "typed_variants": typed["typed_variants"], "domain": typed["domain"],
            "flow": "failure-flow/failure-flow.json", "linked_words": "linked-guards/linked-guards.json",
            "typed_contracts": "typed-guard-contracts/failure-guard-contracts.json",
        }
        registers = link_register.run(image, stage / "return-address")
        pairs = link_pairs.run(image, stage / "link-pairs")
        frames = call_frames.run(image, stage / "return-address", stage / "linked-returns")
        physical = physical_returns.run(image, stage / "return-address", stage / "link-pairs",
                                        stage / "linked-returns", proofs / "update", stage / "physical-returns")
        require(all(r["image_sha256"] == report["image_sha256"] for r in (registers, pairs, frames, physical))
                and frames["entries"] == len(registers["routines"]) == len(image.starts)
                and frames["tail_calls"] == registers["counts"]["tail_calls"]
                and pairs["save"] == registers["counts"]["saved"]
                and pairs["restore"] == registers["counts"]["restored"],
                "return-address proofs disagree on their image, routines or instruction inventory")
        report["return_addresses"] = {
            "entries": frames["entries"], "direct_internal_calls": frames["direct_calls"],
            "tail_calls": frames["tail_calls"], "returns": registers["counts"]["returns"],
            "saves": pairs["save"], "restores": pairs["restore"], "domain": frames["domain"],
            "control": "return-address/link-register.json", "byte_memory": "link-pairs/link-pairs.json",
            "continuations": "linked-returns/call-frames.json", "observations": "physical-returns/physical-returns.json",
        }
        require(imagefile.read_bytes() == image.data and corefile.read_bytes() == core_bytes,
                "progress inputs changed")
        archive = Path(tempfile.mkdtemp(dir=out, prefix="proofs-"))
        report.update(proof_directory=archive.name, core_sha256=sha(core_bytes))
        write_json(stage / "progress.json", report)
        stage.replace(archive)
        write_json(out / "progress.json", report)
    return report


def index_replays(imagefile, corefile, manifest, out, *, partial=False):
    """Index completed standalone replays. The default run executes the proof checkers."""
    image = Image(imagefile)
    core_bytes = corefile.read_bytes()
    core = json.loads(core_bytes)
    references = json.loads(manifest.read_bytes())
    checked = {}
    sources = {}
    for family, ref in references.items():
        path = (manifest.parent / ref["file"]).resolve()
        data = path.read_bytes()
        require(sha(data) == ref["sha256"], f"{family} proof report changed")
        receipt = json.loads(data)
        checked[family] = receipt
        sources[family] = {"report": str(path), "sha256": ref["sha256"]}
        if "core_sha256" in receipt:
            original = (manifest.parent / ref["core"]).resolve() if "core" in ref else corefile
            original_bytes = original.read_bytes() if original != corefile else core_bytes
            original_core = json.loads(original_bytes) if original_bytes != core_bytes else core
            # The reader checker hashes the parsed Core. CRC and scalar checkers hash the file.
            bound = json.dumps(original_core, sort_keys=True).encode() if family == "acyclic" else original_bytes
            require(sha(bound) == receipt["core_sha256"], f"{family} proof report names a different Core")
            if original_bytes != core_bytes:
                sources[family]["reference_core_sha256"] = sha(original_bytes)
                sources[family]["core_equivalence"] = compare_core(original_core, core)
    report = coverage(image, core, checked, partial=partial)
    report.update(core_sha256=sha(core_bytes), evidence_sources=sources,
                  derivation="inventory of previously replayed components; each report locates its own proof objects")
    out.mkdir(parents=True, exist_ok=True)
    write_json(out / "progress.json", report)
    return report


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","out"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--replay-scalars",type=Path,help="directory containing scalar-progress.json and the corresponding SAT refutations")
    parser.add_argument("--index-replays", type=Path,
                        help="index completed checker reports listed in a path-and-digest JSON manifest")
    parser.add_argument("--allow-partial-index", action="store_true",
                        help="list validated entry proofs from a subset of the available families")
    args=parser.parse_args()
    if args.allow_partial_index and not args.index_replays:
        parser.error("--allow-partial-index requires --index-replays")
    if args.index_replays:
        if args.replay_scalars:
            parser.error("--replay-scalars requires a fresh proof run")
        r = index_replays(args.image, args.core, args.index_replays, args.out, partial=args.allow_partial_index)
    else:
        r = run(args.image.resolve(), args.core.resolve(), args.out, args.replay_scalars)
    print(f"Full native progress proofs for {r['core_entries_with_full_progress']} of {r['core_entries']} Core entries")
