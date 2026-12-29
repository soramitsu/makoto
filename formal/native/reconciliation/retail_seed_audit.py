#!/usr/bin/env python3
"""Check the seeded retail inputs in the Lean kernel.

Regenerate every imported proof from the two matching chain builds and
the checked Core. This is a supplemental input qualification, independent
of live Sail execution. The optional register graph checks transfer the
same source result to alternate entries. Binding a machine image to these
rows and establishing the execution observations remain separate obligations.
"""
import argparse
import json
import os
import subprocess
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

if __package__:
    from . import vector_continuous as continuous
else:
    import vector_continuous as continuous

split = continuous.split
check, read, digest = split.check, split.read, split.digest
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

DRIVER = {
    "main.rs": "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45",
    "selfcheck.rs": "f603fdbc75e29f8aee87b1c8f0a1b75d2d1ae51803971ccd1769c54d4ef1b2cd",
}
SEED = 0x0123456789abcdef
ROWS = 1_000_000
CHUNK = 512
BLOCKS = 16
MONITOR_PRINTS = {
    "RetailBoot": ("RetailBoot", ""),
    "RetailMonitor": ("RetailMonitor", "layout geometry disjoint counter unchanged entries mapping "
                                      "image tableBytes storeRegion configuration writes trajectory controls"),
}


CHECKER = "reconciliation/seed_checks"
SEED_CODE = "ec87aeee718e18a5418a861f9e126703b547b477e0d149909566806a213f78a0"
TRACE_SOURCE = "cb083f09e11d8adb1e0cb72ca048af9e40b976f70be7df372641b2cf28a3a5f6"


SCHEDULE = "reconciliation/retail_schedule"
TRACE_PRINTS = {
    "RetailTrace": ("RetailTrace", "length covered durations total offsets segment listed pcs image"),
    "RetailTraceData": ("RetailTraceData", ""),
    "RetailFetch": ("RetailFetch", "inventory bounds timing words count lossless controls cut pcs image visits restricted"),
}


def trace_inputs(image, segments):
    """The native reader compares each offset and binds the trace to the linked pages."""
    pins = [row["chain"] for row in split.sail.qualify_collected.IMAGES]
    check(type(image) is bytes and digest(image) in pins, "wrong retail image")
    calls = run_checker(SCHEDULE, ["branches"], [image])
    records = [read(segments/str(i)/"pc.bin", 8_000_000, f"bad PC recording {i}") for i in range(33)]
    raw = run_checker("reconciliation/retail_trace", ["report"], [image, calls, *records])
    meta, source = raw.split(b"\n", 1)
    sources = {name: source if name == "RetailTraceData" else (HERE/(name+".lean")).read_bytes()
               for name in TRACE_PRINTS}
    return sources, json.loads(meta)


def seed_inputs(columns):
    """Read the checked table and use the native reader's verified batch order."""
    check(len(columns) == 8, "wrong seeded column count")
    raw = run_checker("reconciliation/seed_chunks", ["render"], columns)
    table, _, modules = raw.partition(b"\0")
    names = json.loads(run_checker(CHECKER, ["table"], [table, modules]))
    *batches, certificate = modules.split(b"\0")
    return json.loads(table), dict(zip(names, batches, strict=True)), certificate


def prepare(evidence, support=None, *, trial=None):
    """Rebuild all inputs. Never import a Lean binary from an evidence directory."""
    for variant in ("niuepay-vector", "niuepay-vector-rebuild"):
        for file, pin in DRIVER.items():
            data = read(evidence/variant/"chain"/file, 0x20000, "bad retail driver")
            check(digest(data) == pin, "changed retail driver")
    source = split.vector_verify.source(evidence)
    if trial is None:
        trial = split.propose(evidence)
    check(trial.plan["seed"] == hex(SEED) and trial.plan["rows"] == ROWS and
          trial.plan["steps"] == continuous.STEPS and
          trial.plan["columns"] == list(map(digest, trial.columns)), "different retail workload")
    if support is None:
        sources, prints = split.proof_inputs(evidence, trial)
        for name in ("ContinuousRetail", "HiddenState", "ContinuousHidden"):
            sources[name] = (HERE/(name+".lean")).read_bytes()
            prints[name] = continuous.PRINTS[name]
    else:
        sources, prints = continuous.proof_inputs(evidence, trial, support)
    for name, targets in (
        ("RetailDraw", "advance append join checked verify combine"),
        ("RetailSeed", "exactWord bounded generated cursor scheduled length valid take "
                       "walkBounds totals atPrefix position ordered loaded controls"),
    ):
        sources[name] = (HERE/(name+".lean")).read_bytes()
        prints[name] = (name, targets)
    ends, batches, certificate = seed_inputs(trial.columns)
    for name in batches:
        prints[name] = (name, "batch")
    ledgers = json.loads(run_checker(SCHEDULE, ["prefixes"], [encoded(ends)]))
    check(ledgers == trial.plan["prefixes"], "seeded prefix mismatch")
    last = {"RetailCertificate": certificate, "SeededRetail": (HERE/"SeededRetail.lean").read_bytes()}
    prints["RetailCertificate"] = ("RetailCertificate", "cursor sums")
    prints["SeededRetail"] = ("SeededRetail", "certified actual alternate")
    if support is not None:
        last["SeededSupport"] = (HERE/"SeededSupport.lean").read_bytes()
        prints["SeededSupport"] = ("SeededSupport", "codeRange visits reached joined transfer "
                                    "publication unfiltered restricted")
    check(list(prints) == [*sources, *batches, *last], "missing proof inputs")
    report = dict(source=source, driver_sha256=DRIVER, images=trial.images,
                  schedule=trial.plan, cursors=[hex(s[0]) for s in ends],
                  max_chunk=CHUNK, reductions=sum(s.count(b"decide +kernel") for s in batches.values()),
                  scope="seeded source, ordered initial bytes and conditional continuous machine theorems")
    return sources, batches, last, prints, report


def monitor_inputs(trial, run):
    for name, pin in continuous.ADAPTER.items():
        check(digest((HERE/name).read_bytes()) == pin, "changed observation adapter")
    raw = read(run/"control.bin", 712, "missing runtime control record")
    request, _ = continuous.boot_image(trial.live, trial.columns)
    source = run_checker("reconciliation/boot_monitor", ["module"], [request[:1024], raw])
    return {"RetailBoot": source, "RetailMonitor": (HERE/"RetailMonitor.lean").read_bytes()}, {
        "request": digest(request), "controls": digest(raw), "adapter": continuous.ADAPTER,
        "scope": "counter arithmetic and boot descriptor layout under the monitor correspondence"
    }


def execution_inputs(snapshot, trial, support, archive):
    """Rebuild the decoder masks, PC program, code pages and control record."""
    if __package__:
        from . import hidden_dispatch
    else:
        import hidden_dispatch

    extra, prints = hidden_dispatch.proof_inputs(snapshot, support)
    fetch, pc = trace_inputs(trial.live[2][1], archive)
    monitor, settings = monitor_inputs(trial, archive)
    final = "RetailExecution"
    for files, targets in ((fetch, TRACE_PRINTS), (monitor, MONITOR_PRINTS),
                           ({final: (HERE/(final+".lean")).read_bytes()},
                            {final: (final, "mode visits fetch actual alternate publication")})):
        check(not extra.keys() & files.keys() and list(files) == list(targets), "proof overlap")
        extra.update(files)
        prints.update(targets)
    return extra, prints, dict(trace=pc, monitor=settings)


def qualify(evidence, output, lean_bin, jobs, snapshot=None, sail_source=None, archive=None):
    check(1 <= jobs <= 5, "choose one to five workers")
    files = snapshot, sail_source, archive
    check(all(files) or not any(files), "use --snapshot, --sail-source and --archive together")
    output.mkdir()
    out = output/"lean"
    out.mkdir()
    support = trial = None
    if archive is not None:
        trial = split.propose(evidence)
        checked = continuous.verify(trial, archive)
        support = continuous.vector_hidden.audit(snapshot, sail_source,
                                                  evidence/"niuepay-vector/chain/measure", archive)
        split.write(output/"support.json", support)
    sources, batches, last, prints, report = prepare(evidence, support, trial=trial)
    if support is not None:
        support_sha = digest((output/"support.json").read_bytes())
        checked["registers"] = continuous.register_record(support, support_sha)
        split.write(output/"checked.json", checked)
        extra, targets, execution = execution_inputs(snapshot, trial, support, archive)
        check(not extra.keys() & prints.keys() and list(extra) == list(targets), "repeated module")
        last.update(extra)
        prints.update(targets)
        monitor = execution["monitor"]
        check(monitor["request"] == checked["request_sha256"] and
              monitor["controls"] == checked["controls"]["sha256"], "changed monitor inputs")
        report.update(support_sha256=support_sha, execution=execution,
                      checked_sha256=digest((output/"checked.json").read_bytes()),
                      mode="archive consistency and conditional proof, no live execution")
    prove = split.vector_verify.residual_verify.prove
    version, modules = prove(sources, out, lean_bin, prints=prints)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")

    def batch(name):
        compiler, result = prove({name: batches[name]}, out, lean_bin, prints=prints)
        check(compiler == version, "changed Lean compiler")
        return result

    # Batches import only RetailDraw. Each runs in a separate Lean process
    # and leanchecker independently replays each resulting kernel proof.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for result in pool.map(batch, batches):
            modules.update(result)
    compiler, result = prove(last, out, lean_bin, prints=prints)
    modules.update(result)
    check(compiler == version and list(modules) == list(prints), "incomplete seed qualification")
    report.update(version=version, modules=modules,
                  reports=sum(len(m["theorems"]) for m in modules.values()))
    split.write(output/"report.json", report)
    print(f"Checked {len(modules)} modules, {report['reports']} theorem reports, "
          f"{report['reductions']} kernel reductions for {ROWS} rows.")


def controls():
    """Observe the production command, seeded columns and optional local proof tools."""
    from unittest.mock import patch

    observer = sys.modules[__name__]
    arguments = []
    refusals = []

    def record(operation, *args):
        try:
            operation(*args)
        except ValueError as error:
            refusals.append(str(error))
        else:
            refusals.append(None)

    def capture(**kwargs):
        arguments.append({k: str(v) if isinstance(v, Path) else v for k, v in kwargs.items()})

    def endpoints(row):
        return json.loads(run_checker("reconciliation/seed_chunks", ["prefix"], map(bytes, row)))

    common, files, rows = json.loads(run_checker(CHECKER, ["probes"], []))
    with patch.object(observer, "qualify", capture):
        main(common+files)
    for i in range(0, len(files), 2):
        record(main, common+files[:i]+files[i+2:])
    first = endpoints(rows[0])
    for row in rows[1:]:
        record(endpoints, row)
    with TemporaryDirectory(prefix="retail-driver-") as tmp:
        chain = Path(tmp)/"niuepay-vector/chain"
        chain.mkdir(parents=True)
        (chain/"main.rs").write_bytes(b"changed")
        record(prepare, Path(tmp))
    raw = run_checker(SCHEDULE, ["seed"], [])
    check(len(raw) == 50*ROWS, "wrong column length")
    columns = (raw[:ROWS], *(raw[i*ROWS:(i+8)*ROWS] for i in range(1, 49, 8)), raw[49*ROWS:])
    ends, batches, certificate = seed_inputs(columns)
    code = b"\0".join((encoded(ends), *batches.values(), certificate))
    summary = encoded([arguments, refusals, first, ends[-1], list(batches)])
    print(run_checker(CHECKER, ["seed", SEED_CODE], [summary, code]).decode(), end="")

    proofs = os.environ.get("MAKOTO_TEST_RETAIL_LEAN")
    lean = os.environ.get("MAKOTO_TEST_LEAN_BIN")
    if proofs and lean:
        tools = Path(lean).resolve()
        cases = run_checker(CHECKER, ["waivers"], []).split(b"\0")
        observations = []
        with TemporaryDirectory(prefix="retail-waivers-") as tmp:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp, str(Path(proofs).resolve()))),
                       PATH=str(tools)+os.pathsep+os.environ["PATH"])
            for name, source in zip(("Original", "WrongCursor", "WrongCredit"), cases, strict=True):
                (Path(tmp)/(name+".lean")).write_bytes(source)
                result = subprocess.run([tools/"lean", "-j1", "-s65536", "-DwarningAsError=true",
                                         "-o", name+".olean", name+".lean"],
                                        env=env, cwd=tmp, capture_output=True, text=True)
                observations.append([result.returncode, (result.stdout+result.stderr).strip()])
            outcome = run_checker(CHECKER, ["kernel"], [encoded(observations)])
            subprocess.run([tools/"leanchecker", "Original"], env=env, cwd=tmp, check=True)
            print(outcome.decode(), end="")

    if os.environ.get("MAKOTO_SAIL_SEGMENTS"):
        archive = Path(os.environ["MAKOTO_SAIL_SEGMENTS"])
        root = HERE.parents[2]/"target/services-02"
        image, rebuild = (read(root/name/"chain/measure", 1 << 20, "missing image")
                          for name in ("niuepay-vector", "niuepay-vector-rebuild"))
        sources, report = trace_inputs(image, archive)
        other, rebuilt = trace_inputs(rebuild, archive)
        refusals.clear()
        record(trace_inputs, image[:-1], archive)
        original_read = read

        def substitute(index, replacement):
            target = archive/str(index)/"pc.bin"

            def altered(path, *args):
                return replacement if path == target else original_read(path, *args)

            with patch.object(observer, "read", altered):
                record(trace_inputs, image, archive)

        start = read(archive/"0/pc.bin", 8_000_000, "missing first PC")
        substitute(0, start[:-1])
        substitute(0, bytes([start[0] ^ 4])+start[1:])
        substitute(1, b"")
        raw = read(archive/"1/pc.bin", 8_000_000, "missing batch trace")
        kinds = columns[0][65280:65535]
        original = run_checker(SCHEDULE, ["batch", "65535"], [kinds])
        changed = run_checker(SCHEDULE, ["batch", "65535"], [run_checker(CHECKER, ["swap"], [kinds])])
        substitute(1, changed)
        summary = encoded([sources == other, report["pages_sha256"], rebuilt["pages_sha256"],
                           report["ranges"], report["durations"], refusals])
        inputs = [summary, sources["RetailTraceData"], raw, original, changed]
        print(run_checker(CHECKER, ["trace", TRACE_SOURCE], inputs).decode(), end="")


def main(argv=None):
    if argv is None and sys.argv[1:] == ["--controls"]:
        controls()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 6), default=1)
    for key in ("snapshot", "sail-source", "archive"):
        parser.add_argument("--"+key, type=Path)
    qualify(**vars(parser.parse_args(argv)))


if __name__ == "__main__":
    main()
