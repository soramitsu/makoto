"""Check linked instructions against their signed Core and publish proof evidence."""

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json
import os
import shutil
import subprocess
import sys
import tempfile

from macho import Image, require
from norito import HERE, ROOT, PACKAGE, command, digest, sha, summarize, write_json


def checker_sources(package):
    """Fingerprint the local checker, never generated locks or build outputs."""
    yield package / "Kamotsu.toml"
    yield from (package / "src").rglob("*.mkt")


def proof_sources():
    """Identify the checked-in lift, proof templates and local Lean models."""
    lean = HERE.parent / "lean"
    files = [p for p in HERE.iterdir() if p.suffix in {".py", ".lean", ".inc", ".cpp"}]
    files.append(HERE / "benchmark_result.sh")
    files.append(HERE / "core_lrat.sh")
    files.append(HERE / "binding_controls/cases.json")
    for package in ("binding_controls", "copy_loop", "core_controls", "core_tables", "diagnostics",
                    "encoder_controls", "frame_obligations", "image", "image_controls", "inventory", "length_loops",
                    "padding_goals", "portable_goals", "rup_check", "signed_abi", "signed_abi/probe",
                    "tail_goals", "timings", "unit_proofs"):
        files.extend(checker_sources(HERE / package))
    files.append(HERE / "diagnostics/windows.json")
    files.extend((HERE / "diagnostics/templates").glob("*.lean.in"))
    files.extend(p for p in (HERE / "saniwa").iterdir() if p.suffix in {".py", ".inc"})
    files.extend(checker_sources(HERE / "saniwa/counterexamples"))
    files.extend(checker_sources(HERE / "saniwa/scalar_checks"))
    files.extend(checker_sources(HERE / "saniwa/span_checks"))
    files.extend((HERE / "saniwa/counterexamples").glob("*.json"))
    files.append(HERE / "saniwa/entries.json")
    files.append(HERE / "saniwa/length_loop.sh")
    files.append(HERE / "saniwa/tail_goals.sh")
    files.extend(p for p in (HERE / "faults").iterdir() if p.suffix in {".py", ".lean"})
    files.append(ROOT / "crates/saniwa/examples/norito_native.rs")
    files.extend((lean / "audit/Norito").glob("*.lean"))
    files.extend((lean / "Makoto").rglob("*.lean"))
    checksum = lean / "audit/Norito/checksum"
    files.extend(checker_sources(checksum))
    files.extend([checksum / "run.sh", HERE / "crc64_contract.sh",
                  lean / "audit/check_norito_crc16.sh", lean / "lean-toolchain"])
    return {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in sorted(files)}


def unit_proof(mode, observations, code, out):
    """Replay a generated Unit module, including the checked-in entry semantics."""
    from core_binding import encoded, run_checker

    header, body = run_checker("unit_proofs", [mode], [encoded(observations), code]).split(b"\n", 1)
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(out.resolve()))
    name = "LibraryEntry" if mode == "adapter" else "ClosedUnit"
    source = out.resolve() / (name + ".lean")
    source.write_bytes(body)
    files = [HERE / "EntryAdapter.lean", source] if mode == "adapter" else [source]
    for file in files:
        command(["lean", "-DwarningAsError=true", "-R", file.parent, "-o",
                 out.resolve() / (file.stem + ".olean"), file], cwd=HERE.parent / "lean", env=env)
    command(["leanchecker", name], cwd=HERE.parent / "lean", env=env)
    return json.loads(header)


def entry_adapter(image, core, out):
    name = "_norito_generated_main"
    pc, code = image.symbol(name)
    facts = {"entry": core["entry"], "function": core["fns"][core["entry"]],
             "address": pc, "export": image.export_address(name)}
    return unit_proof("adapter", facts, code, out)


def closed_units(image, core, out):
    # This rule consumes the source certificate and empty capability closure.
    fields = ("name", "params", "ret", "effects", "requires")
    rows = [[i, pc, *image._ranges[pc], {key: core["fns"][i][key] for key in fields}]
            for i, (pc, _) in image.core_entries(core).items()]
    return unit_proof("leaves", rows, image.data, out)


def add_frame_proofs(image, core, work, results):
    from core_binding import encoded, run_checker
    from frame_closed import run as closed_fixtures
    from literal_cache import run as cached_formatter
    from literal_io import run as literal_ops

    available = {row["name"]: True for group in results.values() for row in group}
    plan = json.loads(run_checker("unit_proofs", ["frame"], [encoded(available)]))
    drivers = {"frame-closed": closed_fixtures, "literal-io": literal_ops, "literal-cache": cached_formatter}
    for name in plan:
        rows = drivers[name](image, core, work / name)
        if name == "literal-cache":
            formatter = next(r for r in results["literal-io"] if r["name"] == "literal::format")
            formatter.update(cache_helper_total=True, cache_helper=rows)
        else:
            results[name] = rows


def run(args, work, out, imagefile, image, core, source):
    with ThreadPoolExecutor(max_workers=2) as pool:
        return check_all(args, work, out, imagefile, image, core, source, pool)


def check_all(args, work, out, imagefile, image, core, source, pool):
    from core_closed import run as closed_core
    from sha_update import run as sha_update
    from sha_final import run as sha_final
    from sha_digest import run as sha_digest
    from sha_test_entries import run as sha_tests
    from sha_padding import run as padding
    from sha_initial import run as initial
    from sha_compress import run as compress
    from crc16 import run as crc16
    from crc64_machine import check as crc64
    from crc64_edges import wrapper as crc64_wrapper
    from header_write import run as header_write
    from frame_write import run as frame_write
    from frame_read import run as frame_read
    from flow import run as control
    from text_copy import run as copy
    from text_object import run as text_object
    from span_calls import run as span_calls
    from arrays import run as array_proofs
    from field_marks import run as field_marks
    from tagged_read import run as tagged_read
    from collection_calls import run as collection_calls
    from length_read import run as prefix_read
    from encoder_calls import run as encoder_calls
    from prepared_frame import run as prepared_frame
    from length_write import run as prefix_write
    from prepared import run as preflight
    from utf8 import run as utf8

    proof_rules = proof_sources()
    corefile = work / "rebuild/library.core.json"
    saved = None
    if args.benchmark_image:
        saved = work / "string-benchmark"
        shutil.copyfile(args.benchmark_image, saved)
    flow_future = pool.submit(control, imagefile, work / "flow")
    timed_future = (
        pool.submit(prepared_frame, saved, work / "prepared-frame", args.replay_frame) if saved else None
    )
    compression_future = pool.submit(compress, image, core, work / "sha-compress")
    with (work / "native-checks.log").open("wb") as log:

        def check(script, *argv):
            command([sys.executable, HERE / script, *argv], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)

        check(
            "core_verify.py",
            "--core",
            corefile,
            "--object",
            imagefile,
            "--output",
            work / "core-proofs",
            *(["--replay", args.replay_core] if args.replay_core else []),
        )
        scalar = json.loads((work / "core-proofs/core-results.json").read_bytes())
        check("utf8_core.py", corefile, "--output", work / "utf8-block")
        command(
            ["sh", ROOT / "formal/lean/audit/check_norito_crc16.sh", "--package", PACKAGE],
            cwd=ROOT,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    require(
        scalar["image_sha256"] == sha(image.data) and scalar["core_sha256"] == sha(corefile.read_bytes()),
        "scalar proof identities differ",
    )
    counts = crc16(image, core)
    utf = utf8(image, core)
    (work / "copy").mkdir()
    copy_result = copy(image, core, work / "copy")
    certificate = json.loads(args.ofuda.read_bytes())
    require(
        all(not v for v in certificate["capabilities"].values()), "Unit rule needs capability-free closure"
    )
    from saniwa.verify import native_evidence

    a2_future = pool.submit(
        native_evidence, imagefile, args.artifact, args.ofuda, work / "saniwa-native", args.replay_native_a2
    )
    unit_results = closed_units(image, core, work / "closed-unit")
    pad_results = padding(image, core, work / "sha-padding")
    objects = text_object(image, core, work / "text-objects")
    writers = prefix_write(image, core, work / "length-write", Image(saved) if saved else None)
    timed_prefix = writers.pop("benchmark::put_prefix", None)
    results = {
        "length-write": [
            {
                "name": k,
                "reachable_words": v,
                "domain": "valid Darwin ABI and disjoint mutable and immutable loans",
            }
            for k, v in writers.items()
        ],
        "sha-padding": pad_results,
        "closed-unit": unit_results,
        "text-object": [
            {"name": k, "reachable_words": v, "domain": "valid ABI, disjoint slice loans, certified callees"}
            for k, v in objects.items()
        ],
        "core-arm64": scalar["entries"],
        "text-copy": [copy_result],
        "crc16": [
            {"name": "literal::" + k, "reachable_words": v, "domain": "valid slice and end ≤ length"}
            for k, v in counts.items()
        ],
        "utf8": [
            {
                "name": k,
                "reachable_words": v,
                "domain": ("valid span bounds" if k.endswith("::utf8_words") else "valid slice descriptors"),
            }
            for k, v in utf.items()
        ],
    }

    def covered(*names):
        available = {row["name"] for group in results.values() for row in group}
        require(set(names) <= available, "missing native callee proof: " + str(set(names) - available))

    def entries(counts, domain):
        return [{"name": k, "reachable_words": v, "domain": domain} for k, v in counts.items()]

    covered("payload::read_word")
    results["length-read"] = entries(
        prefix_read(image, core, work / "length-read"),
        "valid read-only input slice and disjoint ABI result slot",
    )
    covered("payload::get_prefix")
    results["collection-calls"] = entries(
        collection_calls(image, core, work / "collection-calls"),
        "read-only input, valid disjoint result and iterator loans, checked prefix bounds",
    )
    covered("payload::get_span")
    results["tagged-read"] = entries(
        tagged_read(image, core, work / "tagged-read"),
        "read-only input, valid disjoint result slot, checked field-span bounds",
    )
    covered("payload::get_span", "payload::put_prefix", "payload::varint_width", "simdutf8::valid_utf8")
    results["span-calls"] = entries(
        span_calls(image, core, work / "span-calls"),
        "valid nonwrapping disjoint input, output, result and Writer loans, libc memcpy semantics",
    )
    covered("payload::array_stride")
    results["arrays"] = entries(
        array_proofs(image, core, work / "arrays"),
        "valid disjoint input and output slices, valid Layout and Writer ABI",
    )
    covered("text::write", "payload::write_signed", "payload::put_prefix")
    results["encoder-calls"] = entries(
        encoder_calls(image, core, work / "encoder-calls"), "valid Writer, slice and immutable argument loans"
    )
    (work / "payload-copy").mkdir()
    results["payload-copy"] = [copy(image, core, work / "payload-copy", full_source=True)]
    results["sha-initial"] = initial(image, core, work / "sha-initial")
    results["sha-compress"] = compression_future.result()
    results["sha-update"] = sha_update(image, core, work / "sha-update")
    results["sha-final"] = sha_final(image, core, work / "sha-final")
    results["sha-digest"] = sha_digest(image, core, work / "sha-digest")

    def available():
        return {row["name"] for group in results.values() for row in group}

    results["sha-tests"] = sha_tests(image, core, work / "sha-tests", available())
    flow = flow_future.result()
    blocks = crc64(imagefile, "_mk_crc64_xz_copy", True)
    results["crc64"] = [crc64_wrapper(image, core, blocks)]
    require(
        any(row["name"] == "frame::write_word" for row in results["core-arm64"]),
        "header writer requires the proved native write_word",
    )
    results["header-write"] = [header_write(image, core, work / "header-write")]
    results["frame-write"] = frame_write(image, core, work / "frame-write")
    covered("payload::varint_width", "payload::put_prefix", "frame::seal_frame")
    results["field-marks"] = entries(
        field_marks(image, core, work / "field-marks"),
        "valid nonwrapping archive, schema and Writer loans, libc memmove semantics",
    )
    require(
        any(row["name"] == "frame::read_word" for row in results["core-arm64"]),
        "frame readers require the proved native read_word",
    )
    results["frame-read"] = frame_read(image, core, work / "frame-read")
    results["closed-core"] = closed_core(image, core, work / "closed-core", available())
    blocks["source_correspondence"] = json.loads(command(
        [HERE / "crc64_contract.sh", "--package", PACKAGE], stdout=subprocess.PIPE
    ).stdout)
    require(
        blocks["source_correspondence"]["ofuda_definitions"] == certificate["definitions"],
        "CRC64 source definitions differ from the replayed certificate",
    )
    bench = None
    if saved:
        bench = {
            "prefix_writer": {"reachable_words": timed_prefix},
            "crc64": crc64(saved, "_mk_crc64_update", True),
            "prevalidated_entry": preflight(saved, corefile, work / "preflight"),
        }
        require(
            bench["crc64"]["whole_routine_words"] * 4 == bench["crc64"]["function_bytes"] and timed_prefix,
            "frame composition needs both checked timed callees",
        )
        bench["complete_frame"] = timed_future.result()
        if args.benchmark_log:
            run = subprocess.run([HERE / "benchmark_result.sh", saved, args.benchmark_log],
                                 capture_output=True, text=True)
            require(run.returncode == 0, run.stderr.strip() or "invalid benchmark timing arguments")
            bench["timings"] = json.loads(run.stdout)
    # The private-cache and test entries consume the production call proofs.
    from package_closed import add as add_fixture_proofs

    add_frame_proofs(image, core, work, results)
    add_fixture_proofs(image, core, work, results)
    report = summarize(core, image, results, source, flow, blocks, bench)

    report["entry_adapter"] = entry_adapter(image, core, work / "entry-adapter")
    formatter = next(row for row in results["literal-io"] if row["name"] == "literal::format")
    require(formatter["cache_helper_total"], "private formatter cache contract is incomplete")
    helper_proofs = {
        blocks["symbol"]: "CRC64 copy and polynomial recurrence",
        formatter["cache_helper"]["symbol"]: "literal validation cache on its admitted private state",
        report["entry_adapter"]["symbol"]: "Darwin library Unit entry adapter",
    }
    concrete_addresses = {entry["address"] for entry in report["core_entries"]}
    helpers = []
    for address in sorted(set(image.starts) - concrete_addresses):
        symbol, code = image.function(address)
        require(symbol in helper_proofs, "uncovered compiler-generated routine " + symbol)
        helpers.append(
            {
                "symbol": symbol,
                "address": address,
                "bytes": len(code),
                "machine_sha256": sha(code),
                "property": helper_proofs[symbol],
            }
        )
    require(
        {h["symbol"] for h in helpers} == helper_proofs.keys(), "helper proof refers to an absent routine"
    )
    report["compiler_generated_routines"] = helpers
    report["all_core_entries_checked"] = all(row["normal_return"] for row in report["core_entries"])
    _, portable = a2_future.result()
    require(
        portable["image_sha256"] == report["image_sha256"]
        and portable["source_certificate"] == report["source_certificate"]
        and portable["core_sha256"] == sha(args.artifact.read_bytes()),
        "Saniwa native witness inputs differ from the qualified inputs",
    )
    report["saniwa_native_a2"] = portable
    from faults.verify import proof as check_diagnostics

    faults = check_diagnostics(imagefile, args.artifact, args.ofuda, work / "diagnostics")
    require(
        faults["image_sha256"] == report["image_sha256"]
        and faults["core"] == report["core"]
        and faults["source_certificate"] == source["source_certificate"],
        "native diagnostic inputs differ",
    )
    write_json(work / "diagnostics/diagnostics.json", faults)
    report["fault_diagnostics"] = {k: v for k, v in faults.items() if k != "blocks"}
    report["source_obligations"] = certificate["summary"]
    report["unreachable_intrinsics"] = [
        fn["name"]["name"] for fn in core["fns"] if fn["intrinsic"] is not None
    ]
    report["build"] = source
    require(proof_rules == proof_sources(), "proof rules changed during native verification")
    report["verification_sources_sha256"] = sha(json.dumps(proof_rules, sort_keys=True).encode())
    report["lean_version"] = command(
        ["lean", "--version"], cwd=HERE.parent / "lean", capture_output=True, text=True
    ).stdout.strip()
    # Publish a fresh, self-contained proof directory. Concurrent and failed
    # qualifications cannot mix obligations or replace a previous good report.
    evidence = Path(tempfile.mkdtemp(prefix="proofs-", dir=out))
    try:
        for folder in work.iterdir():
            if folder.is_dir() and folder.name not in {"rebuild", "source"}:
                shutil.move(str(folder), evidence / folder.name)
        for name in ("library.core.json", "library.dylib", "build.json"):
            shutil.copyfile(work / "rebuild" / name, evidence / name)
        shutil.copyfile(args.ofuda, evidence / "norito.ofuda")
        shutil.copyfile(args.artifact, evidence / "norito.core")
        shutil.move(work / "source/norito.evidence", evidence / "norito.evidence")
        require(
            digest("ofuda", (evidence / "norito.ofuda").read_bytes()) == source["source_certificate"]
            and digest("core", (evidence / "norito.core").read_bytes()) == source["canonical_core"],
            "source evidence changed during qualification",
        )
        for name in ("source-replay.log", "native-checks.log"):
            shutil.copyfile(work / name, evidence / name)
        write_json(evidence / "verification-sources.json", proof_rules)
        if saved:
            shutil.copyfile(saved, evidence / "string-benchmark")
            if args.benchmark_log:
                shutil.copyfile(args.benchmark_log, evidence / "string.log")
                require(
                    sha((evidence / "string.log").read_bytes()) == bench["timings"]["log_sha256"],
                    "timings changed during qualification",
                )
        report["proof_directory"] = evidence.name
        write_json(evidence / "coverage.json", report)
        write_json(out / "coverage.json", report)
    except BaseException:
        shutil.rmtree(evidence)
        raise
    return report
