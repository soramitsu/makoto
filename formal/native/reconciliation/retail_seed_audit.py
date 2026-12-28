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
from core_binding import run_checker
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


def seed_inputs(columns):
    """Split the checked state table and the complete Lean modules in batch order."""
    check(len(columns) == 8, "wrong seeded column count")
    table, *modules = run_checker("reconciliation/seed_chunks", ["render"], columns).split(b"\0")
    ends = json.loads(table)
    check(len(ends) == BLOCKS + 1 and ends[0] == [SEED] + [0]*7 and
          all(len(state) == 8 for state in ends), "broken cursor chain")
    check(len(modules) == BLOCKS + 1 and all(modules), "missing proof inputs")
    batches = {f"RetailChunk{i:02d}": src for i, src in enumerate(modules[:-1])}
    return ends, batches, modules[-1]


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
    check([split.schedule.ledger(s[1:]) for s in ends] == trial.plan["prefixes"], "seeded prefix mismatch")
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
    fetch, pc = split.schedule.trace_inputs(trial.live[2][1], archive)
    monitor, settings = monitor_inputs(trial, archive)
    final = "RetailExecution"
    for files, targets in ((fetch, split.schedule.TRACE_PRINTS), (monitor, MONITOR_PRINTS),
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


def main(argv=None):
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
