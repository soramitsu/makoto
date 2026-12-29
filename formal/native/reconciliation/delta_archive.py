#!/usr/bin/env python3
"""Check the retained maintenance delta study offline.

Use this reader from a trusted checkout. All archive files are data. Fresh
certificate replay and Lean checking are separate operations in carry_run.py --variant delta
and delta_verify.py.
"""
import argparse
from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import count_archive, carry_run, delta_verify, room_archive
else:
    import count_archive
    import carry_run
    import delta_verify
    import room_archive

import count_runs
import delta
import delta_checks
import delta_runs
import mixes
import seed_checks
import seed_timing

expect, require = delta_verify.expect, delta_verify.require
verify, load, digest = delta_verify.verify, room_archive.load, mixes.digest
RELINK = "dd1c8f5901e0f8a6afc883d978d335f0722c6508d8b89238382c7f5d9dfe6267"
CONTROLS = "05d1641fa167d85179c0b0b149c246eefdf1a23614687620983dffe9bba6088e"
RESULTS = "c84899f0747b2d476aea65e913c4e02cfba1b3bed6b12621fec783ea87f994f3"


def source_record(root):
    current = delta_verify.source(root)
    with TemporaryDirectory(prefix="check-delta-") as tmp:
        generated = Path(tmp) / "package"
        delta.prepare(root / "run", generated, root / "mutants.py")
        files = verify.inventory(generated)
        require(len(files) == 8 and files == verify.inventory(root / "package"),
                "changed package or source controls")
    run = root / "delta-run"
    image = mixes.arm.Image(run / "measure")
    address, raw = image.symbol(mixes.arm.SYMBOL)
    expect("linked instructions and private frame", [len(raw), mixes.arm.frame_bytes(run / "measure")],
           [354 * 4, 144])
    fixture = delta.fixture(run)
    locked = len(verify.inventory(run / "package/target/release")) + 1
    expect("locked files", locked, carry_run.RELEASES["delta"]["total"] + 3)
    manifests = delta_verify.MANIFESTS
    record = load(root / "replay.json")
    expect("replay record", record, {
        "baseline_manifest_sha256": manifests["run"],
        "count_manifest_sha256": manifests["count-run"],
        "manifest_sha256": manifests["delta-run"],
        "timing": verify.check_timing(run, load(run / "manifest.json")),
        "source": {**current, "c_sha256": fixture.source, "locked_files": locked},
        "rebuild": {
            "object_sha256": fixture.obj, "function_sha256": verify.digest(raw),
            "image_sha256": fixture.image, "entry": hex(address),
            "wrapper_call": verify.arm.adapter(run / "measure")["call"],
            "sections": len(image.sections), "text_bytes": image.text.size,
            "rebuild_sha256": RELINK, "whole_file_identical": fixture.image == RELINK,
        },
    })
    return current["summary"]


def proof(root):
    out = root / "proof"
    modules, core = delta_verify.projections(root)
    saved = load(out / "report.json")
    expect("retained Lean evidence", saved, delta_verify.report(out, modules, core, saved["lean"]))
    require({p.name for p in out.iterdir()} ==
            {"report.json", *(k + "." + ext for k in modules for ext in ("lean", "olean", "log"))},
            "unexpected proof files")
    return {"modules": len(modules), "reports": sum(len(x["theorems"]) for x in saved["modules"].values()),
            "sites": sum(core["sites"].values()), "controls": len(core["controls"]),
            "row_counterexamples": len(core["row"]["controls"]),
            "column_controls": len(core["columns"]["controls"])}


def correctness(root, independent):
    run = root / "delta-run"
    fixture = delta.fixture(run)
    checks = root / "checks"
    seeds = seed_checks.replay(run, fixture, root / "seeds")
    expect("seed checks", load(checks / "seeds.json"), seeds)
    data = (root / "seeds/snapshots.csv").read_bytes()
    if independent:
        require(data == ("\n".join(seed_checks.independent()) + "\n").encode("ascii"),
                "independent sums disagree")
    prefixes = seed_timing.expected(data.decode("ascii").splitlines())
    for name in delta_runs.REFERENCES:
        require((root / ("hold-" + name) / "prefixes.csv").read_bytes() == prefixes,
                "timed prefixes differ from the full seed oracle")
    threshold = delta_checks.replay(run, fixture, root / "threshold")
    threshold["rejected"] = delta_checks.controls(run, fixture, root / "threshold")
    expect("threshold cases", load(checks / "threshold.json"), threshold)
    return {"rows": seeds["rows"], "snapshots": seeds["snapshots"], "independent": independent,
            "threshold_snapshots": threshold["snapshots"], "controls": len(threshold["rejected"])}


def measurements(root):
    base = root / "delta-run"
    reports = {}
    cpu = None
    for key, reader, run in (("quiet", count_runs, root / "count-run"), ("study", delta_runs, base)):
        report = reader.check(run, root / key)
        expect(key + " report", load(root / (key + ".json")), report)
        require((root / (key + ".md")).read_text() == reader.markdown(report), "changed table " + key)
        expect("samples", report["samples"], 120)
        cpu = cpu or report["cpu"]
        expect("processor", report["cpu"], cpu)
        reports[key] = report["missed"]
    for name, ref in delta_runs.REFERENCES.items():
        key = "hold-" + name
        report = seed_timing.replay(base, replace(delta.fixture(base), reference=ref), root / key)
        expect(key + " report", load(root / (key + ".json")), report)
        require((root / (key + ".md")).read_text() == seed_timing.markdown(report),
                "changed table " + key)
        expect("ledger context", [report["cpu"], report["pairs"]], [cpu, 1800])
        reports[key] = report["missed"]
    # run/ is the historical source input. Its earlier timings are not in these reports.
    paths = [p for name in ("count-run", "delta-run", *reports)
             for p in (root / name).rglob("trials.csv")]
    require(len(paths) == len({digest(p) for p in paths}) == 16, "repeated or missing trial file")
    pairs = sum(len(p.read_bytes().splitlines()) - 1 for p in paths)
    expect("observations", pairs, 9600)
    return {"pairs": pairs, "streams": len(paths), "missed": reports}


def check(root, independent=False):
    files = room_archive.check_inventory(root)
    # Bind each measured image, raw observation and log independently of
    # the supplied checksums. Documentation and reader copies may evolve.
    evidence = {key: value for key, value in verify.inventory(root).items()
                if key not in ("README.md", "SHA256SUMS") and not key.startswith("reproduce/")}
    expect("retained evidence", verify.digest(verify.source.canonical(evidence)), RESULTS)
    return {
        "files": files, "source": source_record(root),
        "mutations": count_archive.check_controls(root, 54, carry_run.RELEASES["delta"]["core"], carry_run.RELEASES["delta"]["total"], CONTROLS),
        "proof": proof(root), "correctness": correctness(root, independent),
        "measurements": measurements(root),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="regenerate 21 million input rows")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, args.independent), indent=2, sort_keys=True))
