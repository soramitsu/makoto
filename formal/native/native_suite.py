"""Check linked instructions against their signed Core and publish proof evidence."""

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json
import os
import shutil
import subprocess
import sys
import tempfile

from core_binding import encoded, run_checker
from macho import Image, require
from norito import HERE, ROOT, PACKAGE, command, digest, sha, summarize, write_json


def checker_sources(package):
    """Fingerprint the local checker, never generated locks or build outputs."""
    yield package / "Kamotsu.toml"
    yield from (package / "src").rglob("*.mkt")


def proof_sources(scope="checked"):
    """Identify the checked-in lift, proof templates and local Lean models."""
    return json.loads(run_checker("proof_sources", [scope, ROOT], []))


def check_diagnostics(image, artifact, ofuda, destination):
    """Keep the suite's flat proof archive while the standalone verifier versions each run."""
    with tempfile.TemporaryDirectory(dir=destination.parent) as scratch:
        stage = Path(scratch)
        command(["sh", HERE / "faults/verify.sh", "--image", image, "--core", artifact,
                 "--ofuda", ofuda, "--out", stage], stdout=subprocess.DEVNULL)
        faults = json.loads((stage / "diagnostics.json").read_bytes())
        proof = stage / faults.pop("proof_directory")
        require(proof.parent == stage and proof.name.startswith("proofs-"), "invalid proof archive")
        proof.rename(destination)
        return faults


def select_calls(name, core, image=None):
    inputs = [encoded(core), (HERE / "checked_calls" / (name + ".json")).read_bytes()]
    if image is not None:
        inputs.extend([encoded(image.entry_metadata(core)["entries"]), image.data])
    return run_checker("core_tables", ["select"], inputs)


def checked_module(out, name, source, dependency=(), log=None):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    formal = HERE.parent / "lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(formal / ".lake/build/lib/lean")]))
    command = ["lake", "env", "lean", "-DwarningAsError=true"]
    options = dict(cwd=formal, env=env, check=True, stdout=log, stderr=log)
    modules = (dependency,) if isinstance(dependency, str) else dependency
    for module in modules:
        subprocess.run([*command, "-R", HERE, "-o", out / (module + ".olean"), HERE / (module + ".lean")], **options)
    file = out / (name + ".lean")
    file.write_bytes(source)
    subprocess.run([*command, "-R", out, "-o", file.with_suffix(".olean"), file], **options)
    subprocess.run(["lake", "env", "leanchecker", name], **options)


def prefix_check(mode, routine, target):
    packet = dict(base=routine.base, code=routine.words, target=target)
    return json.loads(run_checker("length_read", [mode], [encoded(packet)]))


def prove_prefix(rows, out, obligations=""):
    """The independent release decoder supplies its own checked table and obligations."""
    source = run_checker("length_read", ["--theorem"], [encoded(rows)], trailing=[HERE / "LengthRead.lean.inc"])
    checked_module(out, "LengthReadCandidate", source + obligations.encode())


def linked_selection(name, core, image=None):
    inputs = [encoded(core), (HERE / name / "core.json").read_bytes()]
    if image is not None:
        inputs.extend([encoded(image.entry_metadata(core)["entries"]), image.data])
    return run_checker("core_tables", ["select"], inputs)


def read_prefixes(image, core, out):
    selected = linked_selection("length_read", core, image)
    header, source = run_checker("length_read", ["--linked"], [selected],
                                 trailing=[HERE / "LengthRead.lean.inc"]).split(b"\n", 1)
    checked_module(out, "LengthReadCandidate", source)
    return json.loads(header)


def bind_writer(core):
    selected = linked_selection("length_write", core)
    ids = json.loads(run_checker("length_write", ["bind"], [selected]))
    return {tuple(k.split("::")): i for k, i in ids.items()}


def width_partition_lemmas():
    return json.loads(run_checker("release/field_trace", ["widths"], []))


def writer_proof(lemmas, out, log=None):
    source = run_checker("length_write", ["prove"], [encoded(lemmas)], trailing=[HERE / "LengthWrite.lean.inc"])
    checked_module(out, "LengthWriteCandidate", source, log=log)


def write_prefixes(image, core, out, benchmark=None):
    inputs = [linked_selection("length_write", core, image), encoded(width_partition_lemmas()),
              (HERE / "LengthWrite.lean.inc").read_bytes()]
    if benchmark is not None:
        inputs.extend([run_checker("image", ["index"], [benchmark.data]), benchmark.data])
    mode = "timed" if benchmark is not None else "linked"
    header, source = run_checker("length_write", [mode], inputs).split(b"\n", 1)
    checked_module(out, "LengthWriteCandidate", source)
    return json.loads(header)


def linked_address(routine, offset, register=None):
    """Read one BL or an ADRP/LDR pair, retaining the caller's coverage."""
    packet = dict(pc=routine.base + offset, code=[routine.get(offset)])
    if register is not None:
        packet["reg"] = register
        packet["code"].append(routine.get(offset + 4))
    mode = "call" if register is None else "got"
    return int(run_checker("text_object", [mode], [encoded(packet)]))


def bind_text(core):
    """Check the pinned methods and return the ABI size of text::Text."""
    selected = linked_selection("text_object", core)
    return int(run_checker("text_object", ["bind"], [selected]))


def text_bindings(image):
    return {"bindings": [[address, *row] for address, row in sorted(image.bind_names.items())]}


def text_layout(routine, image, imports, probes):
    packet = dict(base=routine.base, code=routine.words, imports=sorted(imports.items()),
                  probes=sorted(probes), **text_bindings(image))
    return json.loads(run_checker("text_object", ["empty"], [encoded(packet)]))["observed"]


def text_assignment(routine, validator, *, imports=None, copy=None):
    packet = dict(base=routine.base, code=routine.words, validator=validator, copy=copy)
    if imports is not None:
        packet["imports"] = sorted(imports.items())
    mode = "assign" if imports is None else "release"
    return json.loads(run_checker("text_object", [mode], [encoded(packet)]))


def text_object(image, core, out, *, release=False):
    selected = linked_selection("text_object", core, image)
    linkage = run_checker("image", ["linkage"], [image.data])
    inputs = [selected, linkage, encoded(text_bindings(image))]
    mode = "optimized" if release else "linked"
    packet = run_checker("text_object", [mode], inputs, trailing=[HERE / "TextObject.lean.inc"])
    header, proof = packet.split(b"\n", 1)
    checked_module(out, "TextObjectCandidate", proof, ("TextCopy", "TextObject"))
    return json.loads(header)


def copy_proof(image, core, out, *, full_source=False):
    """Submit the linked slice proof to the same Lean checker as text_copy.sh."""
    source = encoded(core)
    if full_source:
        body = run_checker("text_copy", ["function"], [source])
        require(run_checker("copy_loop", [], [body]) == b"ok\n", "invalid copy loop result")
    linkage = run_checker("image", ["linkage"], [image.data])
    ranges = encoded(image.entry_metadata(core)["entries"])
    mode = "payload" if full_source else "text"
    packet = run_checker("text_copy", [mode], [source, ranges, image.data, linkage])
    header, proof = packet.split(b"\n", 1)
    checked_module(out, "CopyCandidate", proof, "TextCopy")
    return json.loads(header)


def collection_calls(image, core, out):
    selected = select_calls("collection", core, image)
    header, source = run_checker("checked_calls", ["collection"], [selected]).split(b"\n", 1)
    plan = json.loads(header)
    for name, (mode, packet) in plan["wrappers"].items():
        count = int(run_checker("length_read", [mode], [encoded(packet)]))
        require(count == plan["rows"][name], "uninterpreted tail wrapper")
    checked_module(out, "CollectionCases", source, "Collections")
    return plan["rows"]


def tagged_read(image, core, out, domains=None):
    selected = select_calls("tagged", core, image)
    if domains is None:
        packet = run_checker("checked_calls", ["tagged"], [selected])
    else:
        readers = ("payload::get_tagged", "payload::read_option", "payload::read_result")
        entries = image.core_entries(core)
        ids = json.loads(selected)["ids"]
        for name in (*readers, "payload::get_prefix"):
            require(entries[ids[name]] == domains.entries[name], "different linked tagged reader or prefix routine")
        projections = {name: domains.project(name) for name in readers}
        packet = run_checker("checked_calls", ["tag-project"], [selected, encoded(projections)])
    header, data = packet.split(b"\n", 1)
    mode = "project" if domains is not None else "checked"
    source = run_checker("tagged_read", [mode], [data], trailing=[HERE / "TaggedRead.lean.inc"])
    checked_module(out, "TaggedRead", source)
    return json.loads(header)


def encoder_calls(image, core, out):
    selected = select_calls("encoder", core, image)
    header, packet = run_checker("checked_calls", ["encoders"], [selected]).split(b"\n", 1)
    source = run_checker("encoder_calls", [], [packet], trailing=[HERE / "EncoderCalls.lean.inc"])
    checked_module(out, "EncoderCallsCandidate", source)
    return json.loads(header)


def span_wrappers(selected, out, records=None):
    inputs = [selected, (HERE / "SpanCalls.lean.inc").read_bytes()]
    if records is not None:
        inputs.append(encoded(records))
    mode = "span-project" if records is not None else "spans"
    header, source = run_checker("checked_calls", [mode], inputs).split(b"\n", 1)
    checked_module(out, "SpanCallCandidate", source, "TextCopy")
    return json.loads(header)


def span_calls(image, core, out):
    from macho import linkage

    selected = select_calls("span", core, image)
    entries = json.loads(selected)["entries"]
    imports, _ = linkage(image)
    packet = dict(entries["payload::put_span"], target=entries["payload::put_prefix"]["base"],
                  memcpy=[pc for pc, symbol in imports.items() if symbol == "_memcpy"])
    n = int(run_checker("checked_calls", ["put-span"], [encoded(packet)]))
    return {"payload::put_span": n, **span_wrappers(selected, out)}


def caller_cases(routine, module, name, target):
    packet = dict(module=module, name=name, target=target, base=routine.base, code=routine.words)
    seen, rows = json.loads(run_checker("checked_calls", ["rows"], [encoded(packet)]))
    routine.seen.update(seen)
    return rows


def bind_buffers(name, core):
    selected = run_checker("core_tables", ["select"],
                           [encoded(core), (HERE / "checked_buffers" / (name + ".json")).read_bytes()])
    data = run_checker("checked_buffers", ["bind-" + name], [selected])
    return {tuple(k.split("::")): i for k, i in json.loads(data).items()}


def return_observations(image):
    """Obtain the same checked layout and packed SP depths as the return proof."""
    index, linkage = (run_checker("image", [mode], [image.data]) for mode in ("index", "linkage"))
    packet = run_checker("release/return_replay", ["depths"], [index, linkage, image.data])
    layout, environment, code = packet.split(b"\n", 2)
    marks = run_checker("linked_flow", ["batch"], [environment, code])
    return json.loads(layout), run_checker("release/return_replay", ["pack"], [layout, marks])


def return_stage(mode, image, *paths):
    """Provide immutable image and guard bytes to the linked return replay."""
    packages = ["release/return_replay"]
    if mode != "loans":
        packages.append("image")
    if mode in ("links", "pairs"):
        packages.append("linked_flow")
    packages.append("release/link_marks" if mode == "links" else "release/return_sites")
    args = ["sh", HERE / "release/return_sites.sh", mode]
    with tempfile.TemporaryDirectory(prefix="return-inputs-") as tmp:
        if image is not None:
            present = Path(tmp) / "library.dylib"
            present.write_bytes(image.data)
            args.append(present)
        if mode == "probes":
            guards = Path(tmp) / "guards.json"
            guards.write_bytes(encoded(paths[0]))
            paths = (guards, paths[1])
        subprocess.run([*args, *paths], env=checker_environment(packages), check=True, stdout=subprocess.PIPE)
    if mode == "loans":
        return json.loads((paths[0] / "physical-call-windows/physical-call-loans.json").read_bytes())
    stem = {"links": "link-register", "pairs": "link-pairs", "frames": "call-frames",
            "physical": "physical-returns", "probes": "probes"}[mode]
    return json.loads((paths[-1] / (stem + ".json")).read_bytes())


def checker_environment(packages):
    """Pass the suite's locally built checkers to a native replay command."""
    from core_binding import checker_path

    env = os.environ.copy()
    for package in packages:
        key = "IMAGE_READER" if package == "image" else Path(package).name.upper()
        env["MAKOTO_" + key] = str(checker_path(package))
    return env


def field_proof(imagefile, corefile, out, mode, payload=None):
    env = checker_environment(("image", "core_tables", "checked_buffers", "checked_calls",
                               "release/field_trace", "release/field_paths"))
    args = ["sh", HERE / "release/fields.sh", "--" + mode]
    if payload is not None:
        args.append(payload)
    result = subprocess.run([*args, imagefile, corefile, out], env=env, check=True, stdout=subprocess.PIPE)
    if mode in ("progress", "encoder"):
        name = "field-progress.json" if mode == "progress" else "field-wrapper.json"
        return json.loads((out / name).read_bytes())
    return json.loads(result.stdout)


def checked_path(routine, mode, **linked):
    packet = dict(base=routine.base, code=routine.words, **linked)
    data, seen = json.loads(run_checker("checked_buffers", [mode], [encoded(packet)]))
    routine.seen.update(seen)
    return data


def array_proofs(image, core, out, decoder=None):
    from utf8 import Routine

    ids = bind_buffers("array", core)
    entries = image.core_entries(core)
    write, read, enc = (Routine(*entries[ids[k]]) for k in
                        (("payload", "write_array"), ("payload", "read_array"), ("encoder", "write_array")))
    records = decoder(write, "write") if decoder else checked_path(write, "write_paths")
    checks = decoder(read, "read") if decoder else checked_path(read, "read_paths")
    rows = caller_cases(enc, "encoder", "write_array", write.base)
    require(len(enc.seen) == len(enc.words), "unhandled encoder array instruction")
    data = dict(write=records, read=checks, encoder=rows)
    source = run_checker("checked_buffers", ["arrays"], [encoded(data)], trailing=[HERE / "Arrays.lean.inc"])
    checked_module(out, "ArrayCandidate", source)
    return {"payload::write_array": len(write.seen), "payload::read_array": len(read.seen),
            "encoder::write_array": len(enc.seen)}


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
    from functools import partial
    from core_binding import literal_replay

    available = {row["name"]: True for group in results.values() for row in group}
    plan = json.loads(run_checker("unit_proofs", ["frame"], [encoded(available)]))
    drivers = {"frame-closed": closed_fixtures, "literal-io": partial(literal_replay, "public"),
               "literal-cache": partial(literal_replay, "cache")}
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
    from macho import check_update
    from sha_final import run as sha_final
    from sha_digest import run as sha_digest
    from sha_test_entries import run as sha_tests
    from macho import check_padding as padding
    from macho import check_initial as initial
    from macho import check_compression as compress
    from crc16 import run as crc16
    from crc64_edges import check_machine as crc64, wrapper as crc64_wrapper
    from core_binding import frame_replay
    from frame_read import run as frame_read
    from macho import check_flow
    from prepared_frame import run as prepared_frame
    from prepared_frame import prepared_preflight as preflight
    from utf8 import run as utf8

    proof_rules = proof_sources()
    corefile = work / "rebuild/library.core.json"
    saved = None
    if args.benchmark_image:
        saved = work / "string-benchmark"
        shutil.copyfile(args.benchmark_image, saved)
    flow_future = pool.submit(check_flow, imagefile, work / "flow")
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
        check("utf8.py", "--core", corefile, "--output", work / "utf8-block")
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
    copy_result = copy_proof(image, core, work / "copy")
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
    writers = write_prefixes(image, core, work / "length-write", Image(saved) if saved else None)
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
        read_prefixes(image, core, work / "length-read"),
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
    results["payload-copy"] = [copy_proof(image, core, work / "payload-copy", full_source=True)]
    results["sha-initial"] = initial(image, core, work / "sha-initial")
    results["sha-compress"] = compression_future.result()
    results["sha-update"] = check_update(image, core, work / "sha-update")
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
    results["header-write"] = [frame_replay("header", image, core, work / "header-write")]
    results["frame-write"] = frame_replay("write", image, core, work / "frame-write")
    covered("payload::varint_width", "payload::put_prefix", "frame::seal_frame")
    results["field-marks"] = entries(
        field_proof(imagefile, corefile, work / "field-marks", "checked"),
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
