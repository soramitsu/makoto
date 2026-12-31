"""Marshal in-memory proof observations for the Makoto Core checker."""

import atexit
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from threading import Lock


_build = Lock()


@lru_cache(maxsize=None)
def _checker(package, *, binary=None):
    # Proof workers may need hundreds of bindings. Build once per process,
    # from local checker sources only, outside both checkout and evidence.
    root = Path(__file__).resolve().parent
    if package == "s1_claims":
        if os.environ.get("S1_CLAIMS_DRIVER"):
            return Path(os.environ["S1_CLAIMS_DRIVER"]).resolve(strict=True)
        source = root.parent / "lean/audit/S1/claims"
        binary = "s1_claims"
    elif package == "receipt_identity":
        source = root.parent / "lean/audit/NativeProof/receipt_identity"
    else:
        source = (root / package).resolve()
        if root not in source.parents:
            raise ValueError("expected a checker under formal/native")
    name = source.name if binary is None else binary
    if not name or name != Path(name).name or name in (".", ".."):
        raise ValueError("expected a package executable name")
    work = tempfile.TemporaryDirectory(prefix=source.name + "-")
    atexit.register(work.cleanup)
    stage = Path(work.name)
    # The receipt readers always use Makoto. Shared image readers also
    # serve separate toolchain qualifications, so select the self-hosted
    # build there only when the caller names its tools explicitly.
    shared = source in (root / "image", root / "reconciliation/boundary_bindings")
    if (source in (root / "reconciliation/seed_words", root / "reconciliation/refill_words",
                   root / "reconciliation/capture_rows", root / "reconciliation/measured_code")
            or (shared and os.environ.get("MAKOTO_TOOLS"))):
        subprocess.run(["sh", root / "reconciliation/receipt_build.sh", source.name, stage / name],
                       check=True)
        return stage / name
    if source in (root / "s1_contracts", root / "s1_counter", root / "s1_borrow",
                  root / "s1_comparison", root / "s1_data"):
        # Preserve the native ZIP and source-pin readers' relative dependencies.
        dependency = "toml_v1" if source.name in ("s1_comparison", "s1_data") else "flate2"
        library = root.parents[1] / "libraries" / dependency
        target = stage / "libraries" / dependency
        shutil.copytree(library / "src", target / "src")
        shutil.copy2(library / "Kamotsu.toml", target)
        stage = stage / "formal/native" / source.name
        stage.mkdir(parents=True)
    elif source == root / "windows/core_sources":
        # Mirror the relative dependency inside the disposable work tree.
        # Only checkout sources participate. Evidence cannot supply a path.
        library = stage / "core_tree"
        shutil.copytree(root / "core_tree/src", library / "src")
        shutil.copy2(root / "core_tree/Kamotsu.toml", library)
        stage = stage / "windows/core_sources"
        stage.mkdir(parents=True)
    elif source in (root / "frame_obligations", root / "frame_trace", root / "frame_closed", root / "ccitt_machine"):
        dependencies = [] if source.name in ("frame_closed", "ccitt_machine") else ["frame_distance"]
        if source.name != "frame_obligations":
            dependencies.extend(["word_terms", "frame_machine"])
        for dependency in dependencies:
            library = stage / dependency
            shutil.copytree(root / dependency / "src", library / "src")
            shutil.copy2(root / dependency / "Kamotsu.toml", library)
        stage = stage / source.name
        stage.mkdir()
    elif source == root / "release/literal_machine":
        for dependency in ("word_terms", "frame_machine", "release/term_bindings"):
            library = stage / dependency
            shutil.copytree(root / dependency / "src", library / "src")
            shutil.copy2(root / dependency / "Kamotsu.toml", library)
        stage = stage / "release/literal_machine"
        stage.mkdir()
    elif source in (root / "release/slot_claims", root / "release/frame_paths"):
        library = stage / "term_bindings"
        shutil.copytree(root / "release/term_bindings/src", library / "src")
        shutil.copy2(root / "release/term_bindings/Kamotsu.toml", library)
        stage = stage / source.name
        stage.mkdir()
    shutil.copy2(source / "Kamotsu.toml", stage)
    shutil.copytree(source / "src", stage / "src")
    subprocess.run([os.environ.get("KAMOTSU", "kamotsu"), "--package", stage, "build"],
                   check=True, stdout=subprocess.DEVNULL)
    return stage / "target" / "debug" / (name + (".exe" if os.name == "nt" else ""))


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


@lru_cache(maxsize=1)
def _streaming_checker():
    work = tempfile.TemporaryDirectory(prefix="norito-rup-")
    atexit.register(work.cleanup)
    binary = Path(work.name) / "rup"
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                    Path(__file__).with_name("rup.cpp"), "-o", binary], check=True)
    return binary


def replay(cnf, proof):
    """Check the exact DIMACS and LRAT files independently of Lean's reflection."""
    # Large refutations can exceed a gigabyte. Preserve the streaming
    # implementation for these inputs and for unusually large formulas.
    stream = Path(proof).stat().st_size >= 1024 * 1024 or Path(cnf).stat().st_size > 128 * 1024 * 1024
    with _build:
        checker = _streaming_checker() if stream else _checker("rup_check")
    checked = subprocess.run([checker, cnf, proof], capture_output=True, text=True)
    if checked.returncode:
        raise ValueError(checked.stderr.strip() or "native RUP checker failed")


def pack_proofs(directory):
    """Compress the refutations of a finished run. A replay restores the exact bytes."""
    script = Path(__file__).resolve().with_name("proof_store.sh")
    subprocess.run(["sh", script, "pack", directory], check=True)


def checker_path(package, *, binary=None):
    """Reuse the same checked executable for in-memory and file-based jobs."""
    with _build:
        return _checker(package) if binary is None else _checker(package, binary=binary)


def run_checker(package, args, inputs, *, trailing=(), binary=None):
    checker = checker_path(package, binary=binary)
    with tempfile.TemporaryDirectory(prefix="core-inputs-") as temp:
        paths = []
        for i, data in enumerate(inputs):
            path = Path(temp) / str(i)
            path.write_bytes(data)
            paths.append(path)
        result = subprocess.run([checker, *args, *paths, *trailing], capture_output=True)
        if result.returncode or not result.stdout:
            raise ValueError(result.stderr.decode().strip() or "invalid Core inputs")
        return result.stdout


def core_check(mode, *values):
    return run_checker("core_tables", [mode], (v if mode == "source" else encoded(v) for v in values))


def compare_core(reference, candidate):
    return json.loads(core_check("compare", reference, candidate))


def qualified_calls(core, value, *, source_locations=True):
    return json.loads(core_check("qualify" if source_locations else "qualify-no-spans", core, value))


def binding_digest(core, fragment, *, source_locations=True):
    return core_check("digest" if source_locations else "digest-no-spans", core, fragment).decode()


def formatter_cache(core):
    return run_checker("release/literal_machine", ["symbol"], [encoded([fn["name"] for fn in core["fns"]])]).decode()


CRC_HELPER = "_mk_crc64_xz_copy"


def closed_inputs(image, core):
    program = encoded(core)
    return [image.data, program, run_checker("image", ["index"], [image.data]),
            run_checker("image", ["ranges"], [image.data, program]),
            run_checker("image", ["code"], [image.data, encoded([CRC_HELPER])])]


def closed_observations(image, core):
    rows = json.loads(run_checker("frame_closed", ["observe"], closed_inputs(image, core)))
    return {row["fid"]: row for row in rows}


def frame_inputs(image, core, name):
    program = encoded(core)
    ranges = run_checker("image", ["ranges"], [image.data, program])
    if name == "write_header":
        plan = "header"
        links = run_checker("image", ["linkage"], [image.data])
    elif name == "inspect_header_bounded":
        plan, links = "bounded", b"[]"
    else:
        plan = "writer"
        if name in ("inspect_header", "open_frame"):
            bounded = any(fn["name"] == {"module":"frame", "name":"inspect_header_bounded"} for fn in core["fns"])
            plan = "stream" if bounded else "reader"
        links = run_checker("image", ["code"], [image.data, encoded([CRC_HELPER])])
    query = HERE / "frame_trace" / (plan + ".json")
    selection = run_checker("core_tables", ["select"], [program, query.read_bytes(), ranges, image.data])
    return [selection, links]


def frame_packet(image, core, name, *args):
    return json.loads(run_checker("frame_trace", [name], frame_inputs(image, core, name), trailing=args))


def linked_entries(image, core, package):
    """Bind linked entries and specifications to one checked program."""
    program = encoded(core)
    ranges = run_checker("image", ["ranges"], [image.data, program])
    query = (HERE / package / "selection.json").read_bytes()
    return run_checker("core_tables", ["select"], [program, query, ranges, image.data])


def crc16(image, core, *, release=False):
    entries = linked_entries(image, core, "ccitt_machine")
    constants = (HERE / "ccitt_machine/constants.json").read_bytes()
    table = run_checker("image", ["constants"], [image.data, constants])
    mode = "release" if release else "checked"
    return json.loads(run_checker("ccitt_machine", [mode], [entries, table]))


def crc64_replay(path, symbol, mutations, proof_dir=None):
    """Use the standalone native driver and collect its verified receipt."""
    with tempfile.TemporaryDirectory(prefix="crc64-replay-") as temp:
        record = Path(temp) / "report"
        cmd = ["sh", HERE / "crc64_edges.sh", "--image", path, "--symbol", symbol, "--receipt", record]
        if mutations:
            cmd.append("--mutations")
        if proof_dir is not None:
            cmd.extend(["--proof-dir", proof_dir])
        env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
                   MAKOTO_CRC64_MACHINE=str(checker_path("crc64_machine")))
        subprocess.run(cmd, check=True, env=env)
        return json.loads(record.read_bytes())


def crc64_wrapper(image, core, helper):
    program = encoded(core)
    ranges = run_checker("image", ["ranges"], [image.data, program])
    plan = (HERE / "crc64_machine/wrapper.json").read_bytes()
    entries = run_checker("core_tables", ["select"], [program, plan, ranges, image.data])
    body = run_checker("image", ["code"], [image.data, encoded([CRC_HELPER])])
    return json.loads(run_checker("crc64_machine", ["wrapper"],
                                  [program, entries, body, image.data, encoded(helper)]))


def crc64_memory(image, direct, out):
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
               MAKOTO_CRC64_MACHINE=str(checker_path("crc64_machine")),
               MAKOTO_LINK_MARKS=str(checker_path("release/link_marks")),
               MAKOTO_CRC_BINDINGS=str(checker_path("release/crc_bindings")))
    subprocess.run(["sh", HERE / "release/crc64_memory.sh", image, direct, out], check=True, env=env)


def _tools(*packages):
    env = os.environ.copy()
    for package in packages:
        key = "IMAGE_READER" if package == "image" else Path(package).name.upper()
        env["MAKOTO_" + key] = str(checker_path(package))
    return env


def utf8_controls(image, core):
    env = _tools("image", "core_tables", "utf8_machine", "release/controls")
    cmd = ["sh", HERE / "release/controls.sh", "utf8", image, core, "--release"]
    output = subprocess.check_output(cmd, text=True, env=env)
    lines = output.splitlines()
    if not lines or lines[-1] != f"{len(lines)-1} mutations rejected.":
        raise ValueError("invalid linked UTF-8 rejection inventory")
    print("\n".join(lines[:-1]))
    return len(lines)-1


def _linked_job(tool, image, core, out, packages, *args):
    cmd = ["sh", HERE / "release" / tool, "--image", image, "--out", out]
    cmd.extend(["--core", core] if core is not None else ["--timed"])
    cmd.extend(args)
    return subprocess.check_output(cmd, env=_tools("image", *packages))


def crc_progress(imagefile, corefile, out, previous=None):
    packages = ["crc64_machine", "release/crc_rank"]
    if corefile is not None:
        packages.append("core_tables")
    args = [] if previous is None else ["--replay", previous]
    _linked_job("crc64_progress.sh", imagefile, corefile, out, packages, *args)
    return json.loads((out / "progress.json").read_bytes())


def checksum_domains(imagefile, corefile, out, previous=None):
    packages = ["core_tables", "frame_trace", "frame_closed", "release/crc_loans"]
    args = [] if previous is None else ["--replay", previous]
    _linked_job("checksum_domains.sh", imagefile, corefile, out, packages, *args)
    return json.loads((out / "domains.json").read_bytes())


def forward_domains(imagefile, corefile, out, previous=None):
    packages = ["core_tables", "checked_calls", "checked_buffers", "text_object", "release/writer_domains"]
    args = [] if previous is None else ["--replay", previous]
    _linked_job("forward_domains.sh", imagefile, corefile, out, packages, *args)
    return json.loads((out / "domains.json").read_bytes())


def _frame_files(temp, image, core):
    binary, program = Path(temp) / "image", Path(temp) / "core"
    binary.write_bytes(image.data)
    program.write_bytes(core.read_bytes() if isinstance(core, Path) else encoded(core))
    return binary, program


def prefix_progress(image, core, out, previous=None):
    with tempfile.TemporaryDirectory(prefix="crc16-input-") as tmp:
        inputs = _frame_files(tmp, image, core)
        packages = ["core_tables", "ccitt_machine", "release/crc_bindings"]
        args = [] if previous is None else ["--replay", previous]
        _linked_job("crc16_progress.sh", *inputs, out, packages, *args)
        return json.loads((out / "progress.json").read_bytes())


def crc_span(image, core, helper, out):
    with tempfile.TemporaryDirectory(prefix="crc64-span-") as tmp:
        inputs = _frame_files(tmp, image, core)
        record = Path(tmp) / "helper"
        record.write_bytes(encoded(helper))
        packages = ["core_tables", "release/crc_bindings"]
        return json.loads(_linked_job("checksum_domains.sh", *inputs, out, packages, "--helper", record))


def crc_read_sources(image, phase, caller=None):
    with tempfile.TemporaryDirectory(prefix="crc64-read-") as tmp:
        path = Path(tmp) / "image"
        path.write_bytes(image.data)
        cmd = ["sh", HERE / "release/crc_schedule/linked.sh", path, phase]
        if caller is not None:
            file = Path(tmp) / "caller"
            file.write_text(caller)
            cmd.append(file)
        env = _tools("image", "crc64_machine", "release/crc_schedule")
        return json.loads(subprocess.check_output(cmd, env=env))


def frame_observation(image, core, mode, site=None):
    with tempfile.TemporaryDirectory(prefix="frame-observe-") as tmp:
        cmd = ["sh", HERE / "release/term_projection/linked.sh", *_frame_files(tmp, image, core), mode]
        if site is not None:
            cmd.append(str(site))
        env = _tools("image", "core_tables", "frame_trace", "release/term_projection")
        output = subprocess.check_output(cmd, env=env).decode()
        if mode == "open-calls":
            return output
        if mode in ("crc-reader", "crc-writer", "open-result", "header-observed"):
            record, source = output.split("\n", 1)
            return source, json.loads(record)
        return json.loads(output)


def header_inputs(imagefile, corefile, artifact, ofuda, definitions):
    """Expose the checked entries and binding to the independent writer observers."""
    from macho import Image

    image = Image(imagefile)
    model = corefile.read_bytes()
    source = artifact.read_bytes()
    core = json.loads(source)
    linked = frame_inputs(image, core, "inspect_header_bounded")
    binding = run_checker("release/header_receipts", ["identity"],
                          [image.data, model, source, ofuda.read_bytes(), definitions.read_bytes(), linked[0]])
    run_checker("frame_trace", ["inspect_header_bounded"], linked, trailing=["bounded"])
    mapped = image.core_entries(core)
    entries = {name.split("::")[1]: (i, *mapped[i]) for name, i in json.loads(linked[0])["ids"].items()}
    return image, core, entries, json.loads(binding)


def header_source(image, core, artifact, ofuda, definitions, stage, replay):
    env = _tools("image", "core_tables", "frame_trace", "frame_obligations", "release/revision",
                 "release/header_receipts", "release/signed", "release/term_projection", "release/frame_paths",
                 "release/progress_audit", "release/progress_goals")
    cmd = ["sh", HERE / "release/header_contract.sh", "--stage",
           image, core, artifact, ofuda, definitions, replay, stage]
    subprocess.run(cmd, env=env, check=True)
    return json.loads((stage / "header-source.json").read_bytes())


def execution_bounds(image, core, out, replay=None, *, mode="bounds", control=None):
    packages = ["release/progress_audit", "release/bulk_paths" if mode == "bulk" else "release/progress_goals"]
    if mode == "empty":
        packages.append("text_object")
    args = ["--replay", replay] if replay is not None else []
    if control is not None:
        args.extend(["--control", control])
    with tempfile.TemporaryDirectory(prefix="progress-") as tmp:
        binary, program = _frame_files(tmp, image, core)
        _linked_job("control_bounds.sh", binary, program, out, packages, "--mode", mode, *args)
    reports = {"bounds": "bounds.json", "widths": "progress.json", "prefix": "prefix-control.json"}
    report = reports.get(mode, mode + "-progress.json")
    return json.loads((Path(out) / report).read_bytes())


def linked_range(image, core, out):
    with tempfile.TemporaryDirectory(prefix='crc-range-') as tmp:
        binary, program = _frame_files(tmp, image, core)
        _linked_job("streaming_range_contract.sh", binary, program, out,
                    ["release/frame_checks", "release/streaming_crc"], "--range-only")
    return json.loads((Path(out) / "streaming-range.json").read_bytes())


def range_source(imagefile, corefile, defsfile, native, out):
    _linked_job("streaming_range_contract.sh", imagefile, corefile, out,
                ["release/frame_checks", "release/streaming_crc"], "--native", native, "--defs", defsfile)
    return json.loads((Path(out) / "source-bridge.json").read_bytes())


def header_replay(mode, image, core, out, *dependencies):
    records = {"slots":"link-slot-header", "frame":"link-slot-frame-writer",
               "result":"link-slot-header-result", "streaming":"streaming-header", "progress":"header-progress"}
    with tempfile.TemporaryDirectory(prefix="header-replay-") as temp:
        binary, program = _frame_files(temp, image, core)
        packages = ["image", "core_tables", "frame_trace", "frame_obligations",
                    "release/term_projection", "release/header_receipts"]
        if mode == "streaming":
            packages.append("release/frame_paths")
        env = _tools(*packages)
        args = ["sh", HERE / "release/link_slot_memory_header.sh", binary, program, out]
        if mode != "slots":
            args.extend(["--" + mode, *dependencies])
        subprocess.run(args, env=env, stdout=subprocess.DEVNULL, check=True)
        return json.loads((out / (records[mode] + ".json")).read_bytes())


def guard_site(image, start, code, depths, terminal, slot):
    """Supply the independent decoder with one proposed code and depth stream."""
    raw = b"".join(word.to_bytes(4, "little") for word in code)
    data = dict(start=start, symbol="", depths=depths, terminal=terminal, slot=slot)
    site = json.loads(run_checker("release/guard_observer", ["one"], [encoded(data), raw]))
    if site is not None:
        site["symbol"] = image.function(start)[0]
    return site


def expected_guarded_entries(names):
    return set(json.loads(run_checker("release/guard_observer", ["expected"], [encoded(sorted(names))])))


def compile_guard_module(path, out):
    subprocess.run(["sh", HERE / "release/guard_observer/compile.sh", path, out], check=True)


def failure_flow(mode, *inputs, announce=False):
    reports = {"canaries": "guards", "flow": "failure-flow", "linked": "linked-guards",
               "typed": "failure-guard-contracts", "normal": "normal-guards", "reload": "reload",
               "bodies": "package-guards", "initial": "initial-guards", "frame": "frame-guards",
               "sha-fixtures": "sha-fixture-guards", "final": "final-guards", "digest": "digest-guards"}
    observers = {"initial": ("initial_effects", "release/guard_writes"),
                 "frame": ("frame_closed", "release/guard_units"),
                 "sha-fixtures": ("sha_wrappers", "release/guard_units"),
                 "final": ("sha_wrappers", "release/guard_windows"),
                 "digest": ("initial_effects", "sha_wrappers", "release/guard_windows")}
    packages = ["release/guard_observer"]
    if mode in observers:
        packages.extend(("release/guard_entries", *observers[mode]))
    else:
        packages.append("release/guard_inventory" if mode == "flow" else "release/guard_goals")
    args = list(inputs)
    with tempfile.TemporaryDirectory(prefix="failure-flow-") as temp:
        if mode == "bodies":
            packages.extend(("release/guard_inventory", "release/guard_writes", "release/guard_bodies"))
        if mode != "linked" and mode != "typed":
            packages.extend(("image", "linked_flow", "release/return_replay"))
        if mode in observers or mode in ("normal", "reload", "bodies"):
            args[:2] = _frame_files(temp, *args[:2])
        elif mode in ("canaries", "flow"):
            image = Path(temp) / "image"
            image.write_bytes(args[0].data)
            args[0] = image
        command = ["sh", HERE / "release/failure_flow.sh", "--mode", mode, *args]
        subprocess.run(command, env=_tools(*packages), check=True, stdout=None if announce else subprocess.DEVNULL)
    out = inputs[{"flow": 1, "normal": 2, "bodies": 2}.get(mode, -1)]
    return json.loads((Path(out) / (reports[mode] + ".json")).read_bytes())


def frame_progress(mode, image, core, out, *archives, replay=None):
    """Run one frame proof from the progress schedule or composition archive."""
    reports = {"domains": "fixture-domains", "public": "domains", "seal_frame": "frame-seal-progress",
               "write_frame": "frame-write-progress", "open_frame": "frame-open-progress",
               "encoder": "encoder-seal-progress", "fixtures": "frame-fixture-progress"}
    packages = ["image", "release/progress_audit", "release/frame_progress"]
    packages.append("release/parse_paths" if mode == "open_frame" else "release/frame_paths")
    if mode in ("domains", "fixtures"):
        packages.append("frame_closed")
    elif mode == "encoder":
        packages.extend(("core_tables", "checked_buffers", "checked_calls"))
    else:
        packages.extend(("core_tables", "frame_trace", "rup_check"))
    with tempfile.TemporaryDirectory(prefix="frame-progress-") as temp:
        files = (image, core) if isinstance(image, Path) else _frame_files(temp, image, core)
        args = ["sh", HERE / "release/frame_seal_progress.sh", "--entry", mode]
        if replay is not None:
            args.extend(["--replay" if mode in ("public", "domains") else "--replay-arguments", replay])
        if mode in ("fixtures", "encoder"):
            args.extend(["--frame-proof", archives[0]])
            archives = archives[1:]
        subprocess.run([*args, *files, out, *archives], env=_tools(*packages), stdout=subprocess.DEVNULL, check=True)
    return json.loads((Path(out) / (reports[mode] + ".json")).read_bytes())


def frame_replay(mode, image, core, out):
    """Use the standalone linked-frame observer on in-memory suite inputs."""
    with tempfile.TemporaryDirectory(prefix="frame-replay-") as temp:
        binary, program = Path(temp) / "image", Path(temp) / "core"
        binary.write_bytes(image.data)
        program.write_bytes(encoded(core))
        env = os.environ.copy()
        if mode == "closed":
            env["MAKOTO_IMAGE_READER"] = str(checker_path("image"))
            env["MAKOTO_FRAME_CLOSED"] = str(checker_path("frame_closed"))
            args = ["sh", HERE / "frame_closed.sh", binary, program, "--output", out]
            return json.loads(subprocess.check_output(args, env=env))
        for package in ("image", "core_tables", "frame_trace", "frame_obligations"):
            key = "IMAGE_READER" if package == "image" else package.upper()
            env["MAKOTO_" + key] = str(checker_path(package))

        def entry(name, folder):
            args = ["sh", HERE / "frame_trace.sh", binary, program, "--entry", name, "--output", folder]
            return json.loads(subprocess.check_output(args, env=env))

        if mode == "header":
            return entry("write_header", out)
        if mode == "write":
            names = ("seal_frame", "write_frame")
        elif mode == "read":
            bounded = any(f["name"] == {"module": "frame", "name": "inspect_header_bounded"} for f in core["fns"])
            names = ("open_frame",) if bounded else ("inspect_header", "open_frame")
        else:
            raise ValueError("unknown frame entry group")
        return [entry(name, out / name) for name in names]


def literal_replay(mode, image, core, out, *dependencies, replay=None, vector=None, scalar=None):
    """Pass in-memory suite inputs to the standalone native replay commands."""
    with tempfile.TemporaryDirectory(prefix="literal-replay-") as temp:
        binary, program = _frame_files(temp, image, core)
        packages = ["image", "core_tables", "release/literal_machine"]
        if mode in ("public", "cache"):
            packages.append("frame_obligations")
        if mode in ("format", "parse"):
            packages.append("release/fixture_progress")
        if mode in ("format", "slots"):
            packages.append("release/term_projection")
        if mode == "parse":
            packages.extend(["release/progress_audit", "release/parse_paths"])
        if mode == "slots":
            packages.append("release/slot_claims")
        if mode == "domains":
            packages.append("release/literal_loans")
        env = _tools(*packages)
        if mode in ("public", "cache"):
            def entry(label, folder):
                args = ["sh", HERE / "literal_io.sh", binary, program, "--entry", label, "--output", folder]
                return json.loads(subprocess.check_output(args, env=env))

            if mode == "cache":
                return entry(mode, out)
            return [entry(label, out / label) for label in ("parse", "format")]
        receipt = {"parse": "literal-parse-progress", "format": "literal-format-progress",
                   "slots": "link-slot-literal", "domains": "domains"}[mode]
        args = ["sh", HERE / "release/literal_format_progress.sh"]
        if mode != "format":
            args.append("--" + mode)
        args.extend([binary, program, out, *dependencies])
        for option, value in (("replay", replay), ("vector", vector), ("scalar", scalar)):
            if value is not None:
                args.extend(["--" + option, value])
        subprocess.run(args, env=env, stdout=subprocess.DEVNULL, check=True)
        return json.loads((out / (receipt + ".json")).read_bytes())


HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def audit_module(folder, name):
    folder = Path(folder).resolve()
    (folder / "audit/Norito").mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(folder))
    subprocess.run(["lean", "-DwarningAsError=true", "-o", folder / f"audit/Norito/{name}.olean",
                    f"audit/Norito/{name}.lean"], cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", f"audit.Norito.{name}"], cwd=FORMAL, env=env, check=True)


def padding(folder):
    audit_module(folder, "FramePadding")


def release_lean(folder, module, source, *, sat=False, previous=None, paths=()):
    """Compile a regenerated release statement and check its object and any SAT proof."""
    folder = Path(folder).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / (module + ".lean")
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (folder, *paths))))
    flags = []
    if sat:
        flags.append(f"-Dsat.solver={HERE / 'core_lrat.sh'}")
        env["MAKOTO_CORE_LRAT_DIR"] = str(folder)
        if previous is not None:
            env["MAKOTO_CORE_REPLAY_DIR"] = str(previous)
        else:
            env.pop("MAKOTO_CORE_REPLAY_DIR", None)
            env["MAKOTO_CORE_CADICAL"] = subprocess.check_output(
                ["lake", "env", "which", "cadical"], cwd=FORMAL, text=True).strip()
    subprocess.run(["lean", *flags, "-DwarningAsError=true", "-R", folder,
                    "-o", path.with_suffix(".olean"), path], cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", module], cwd=FORMAL, env=env, check=True)
    if sat:
        replay(folder / "problem.cnf", folder / "refutation.lrat")


def verify_frame(folder, module, theorem, source, *, namespace_audit=False):
    """Run Lean and both replay checks on the Makoto-generated frame obligation."""
    mode = "scoped" if namespace_audit else "theorem"
    dependency, text = run_checker("frame_obligations", [mode], [
        encoded(dict(module=module, theorem=theorem)), source.encode(), (HERE / "core_axioms.lean.inc").read_bytes(),
    ]).split(b"\n", 1)
    folder = Path(folder).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    if dependency == b"distance":
        audit_module(folder, "SliceDistance")
    elif dependency != b"plain":
        raise ValueError("unexpected frame proof dependency")
    release_lean(folder, module, text.decode(), sat=True)


def _module_check(mode, data):
    return run_checker("release/module_identity", [mode], [encoded(data)])


def closure(seeds, paths, *, artifact_roots):
    """Ask the native archive checker for the transitive source/object inventory."""
    reader = checker_path("release/module_identity")
    result = subprocess.run(
        ["bash", HERE / "release/module_identity/resolve.sh",
         *(arg for path in paths for arg in ("-I", path)),
         *(arg for path in artifact_roots for arg in ("--root", path)), "--", *seeds],
        env=dict(os.environ, MAKOTO_MODULE_IDENTITY=str(reader)), capture_output=True,
    )
    if result.returncode:
        raise ValueError(result.stderr.decode().strip() or "invalid Lean module observations")
    return json.loads(result.stdout)


def assert_objects(expected, actual):
    _module_check('compare',[expected, actual])


@lru_cache(maxsize=None)
def recompile_support(name, source_hash, object_hash):
    """Compile each project support module from its recorded source with Lake's setup."""
    from macho import PIN
    from norito import sha
    rel = Path(*name.split('.'))
    src = (PIN/rel).with_suffix('.lean')
    if not src.is_file():
        return
    if sha(src.read_bytes()) != source_hash:
        raise ValueError('wrong project source for '+name)
    setup = (PIN/'.lake/build/ir'/rel).with_suffix('.setup.json')
    flags = ['--setup',str(setup)] if setup.is_file() else []
    with tempfile.TemporaryDirectory(prefix='norito-support-module-') as tmp:
        obj = Path(tmp)/(name+'.olean')
        env = dict(os.environ, LEAN_PATH=str(PIN/'.lake/build/lib/lean'))
        subprocess.run(['lean','-j1','-R',str(PIN),*flags,'-o',str(obj),str(src)], cwd=PIN, env=env, check=True)
        if sha(obj.read_bytes()) != object_hash:
            raise ValueError('compiled support disagrees with its Lean source: '+name)


def objects(directory, paths):
    """Check every proof object and the transitive Lean dependencies."""
    found = closure(sorted(directory.rglob('*.olean')), paths, artifact_roots=paths)
    for name, identity in found.items():
        recompile_support(name, identity['source_sha256'], identity['object_sha256'])
    return found


def check_archive(report, directory, paths):
    actual = objects(directory, paths)
    assert_objects(report.get('compiled_modules'), actual)
    return actual


def stale_archive_control(directory, paths):
    """Place a different real object beside the original checked source."""
    candidates = sorted(directory.glob('*.olean'))
    if len(candidates) < 2:
        raise ValueError('not enough archived proof modules for control')
    first, second = candidates[:2]
    baseline = closure([first], paths, artifact_roots=paths)
    with tempfile.TemporaryDirectory(prefix='norito-stale-module-') as temp:
        changed = Path(temp)
        source = first.with_suffix('.lean')
        shutil.copyfile(source, changed/source.name)
        shutil.copyfile(second, changed/first.name)
        overlay = [changed,*paths]
        observed = closure([changed/first.name], overlay, artifact_roots=overlay)
        try:
            assert_objects(baseline, observed)
        except ValueError:
            _module_check('stale', [baseline,observed,first.stem])
            return first.stem
    raise ValueError('accepted a substituted compiled proof module')


def module_identity_sources():
    """Return archive checker inputs for gates that record their verification sources."""
    package = HERE/'release/module_identity'
    return [package/'Kamotsu.toml', package/'resolve.sh', *sorted((package/'src').glob('*.mkt'))]


def binding_controls():
    """Observe the actual adapters and staged build for the native test driver."""
    from unittest.mock import patch

    task = (HERE / "binding_controls/cases.json").read_bytes()
    plan = json.loads(run_checker("binding_controls", ["plan"], [task]))
    with patch.object(subprocess, "run", wraps=subprocess.run) as build:
        exe = _checker.__wrapped__("windows/core_sources")
    stage = exe.parents[2]
    library = stage.parents[1] / "core_tree"
    staging = [stage.parent.name, stage.name,
               build.call_args.args[0][1:] == ["--package", stage, "build"],
               (stage / "../../core_tree").samefile(library), library != HERE / "core_tree"]
    copies = [(folder / name).read_bytes()
              for name in ("Kamotsu.toml", "src/core_tree.mkt", "src/core_tree.spec.mkt")
              for folder in (HERE / "core_tree", library)]
    refused = []
    for package, binary in plan["packages"]:
        try:
            _checker(package, binary=binary)
        except ValueError:
            refused.append(True)
        else:
            refused.append(False)
    results = []
    for mode, core, fragment in plan["cases"]:
        try:
            result = (compare_core(core, fragment) if mode == "compare" else
                      binding_digest(core, fragment, source_locations=mode == "digest"))
        except ValueError as error:
            results.append(["error", str(error)])
        else:
            results.append(["ok", result])
    observations = encoded(dict(staging=staging, refused=refused, results=results))
    print(run_checker("binding_controls", ["verify"], [task, observations, *copies]).decode(), end="")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--controls", action="store_true", required=True)
    parser.parse_args()
    binding_controls()
