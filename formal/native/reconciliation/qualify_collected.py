#!/usr/bin/env python3
"""Reproduce the pinned NiuePay chain qualification in a new directory.

Never accept a supplied solver report or Lean object on the command line.
The diagnostic replays retained trials, without running the timed links.
The native release check uses the separately supplied frozen compiler pair.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import arm
else:
    import arm

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "crates/makoto-cgen/benchmarks/reconciliation"))
from run import compile_commands
import order_gate
import blocked

HERE = Path(__file__).resolve().parent
require = arm.require
IMAGE_FIELDS = "reconciliation/image_fields"
LINKS = HERE/"image_fields/links.sha256"
# Commits to the workload name, build, run and ordered tuples of both
# clocks. Pin each complete experiment separately, including both misses.
PLAN = json.loads((HERE / "study_reports/plan.json").read_bytes())
IMAGES = PLAN["images"]
STUDIES = {name: (order_gate.LONG if name == "collected-600" else order_gate.STANDARD, pin)
           for name, pin in zip(PLAN["standard"][:-1], PLAN["standard_clocks"][:-1], strict=True)}


def roots(evidence):
    return [evidence / f"niuepay-{name}{suffix}" for name in STUDIES for suffix in ("", "-rebuild")]


def write(path, report):
    with path.open("x") as stream:
        json.dump(report, stream, allow_nan=False, sort_keys=True, indent=2)
        stream.write("\n")


def clock_identity(blocks):
    clocks = {k: v["sha256"] for k, v in blocks.items()}
    return sha256(json.dumps(clocks, sort_keys=True).encode()).hexdigest()


def measurements(evidence, proof):
    dirs = roots(evidence)
    images = [root / "chain/measure" for root in dirs]
    integrity = json.loads(arm.run_checker(IMAGE_FIELDS, [
        "audit", LINKS, str(len(images)-2), "1", proof/"LinkedMachImage.lean", *images], ()))
    slices = [root/"slices/measure" for root in dirs]
    require(len(slices) == 8, "wrong slice count")
    integrity["slices"] = json.loads(arm.run_checker(IMAGE_FIELDS, ["slices", LINKS, *slices], ()))
    trials, seen, links = {}, set(), []
    for i, (name, (samples, pin)) in enumerate(STUDIES.items()):
        pair = dirs[2*i:2*i+2]
        data = order_gate.replay(*pair, samples=samples)
        blocks = data["blocks"]
        ids = {v["sha256"] for v in blocks.values()}
        require(clock_identity(blocks) == pin and len(ids) == 36 and not ids & seen,
                "changed or repeated clock block")
        seen.update(ids)
        for j, (root, build) in enumerate(zip(pair, data["builds"], strict=True)):
            require(build["images"]["chain"] == integrity["images"][2*i+j]["image_sha256"],
                    "timing link differs from signed pages")
            require(build["images"]["slices"] == integrity["slices"][2*i+j]["image_sha256"],
                    "slice link differs from signed pages")
            record = {}
            for kind in ("slices", "chain"):
                reference = dirs[0] / kind / "measure"
                link = arm.compare_images(reference, root / kind / "measure")
                require(link["sections"] == 16 and link["rebuild_sha256"] == build["images"][kind]
                        and link["function_sha256"] == build["batch"] == integrity["batch_sha256"],
                        "unbound timed section")
                record[kind] = link
            links.append(record)
        trials[name] = data
    return dict(integrity=integrity, links=links, studies=trials)


def bind(production, image_checks, steps, paths, safety, controls):
    """Tie freshly produced reports to the same source, file, ranges and clocks."""
    integrity = image_checks["integrity"]
    proof = production["induction"]
    image = proof["linked_image"]
    modules = proof["modules"]
    require(modules["LinkedMachImage"]["sha256"] == integrity["module_sha256"],
            "different file literal")
    for theorem in ("LinkedService", "LinkedMemory", "LinkedSeries", "LinkedAssertionService",
                    "LinkedAssertionControls"):
        require(modules[theorem]["theorems"], "missing caller proof")
    require(proof["variant"] == "collected" and proof["ofuda"] == production["release"]["ofuda"],
            "different source evidence")
    for report in (image, steps, paths, safety):
        require(report["image_sha256"] == integrity["image_sha256"], "different chain image")
    regions = steps["single_step"]["regions"]
    for name in ("closure", "adapter", "batch"):
        key = name + "_sha256"
        require(image[key] == integrity[key] == regions[name]["sha256"], "different region " + name)
    require(proof["batch"] == safety["batch_sha256"] == controls["batch"] == image["batch_sha256"]
            == production["lrat"]["body"] == production["batch"]["sha256"],
            "different batch")
    expected = {f"{a}->{b}": n for a, group in production["batch"]["paths"].items()
                for b, n in group.items()}
    require(expected == paths["paths"] == safety["batch"]["paths"] and sum(expected.values()) == 60,
            "independent control paths differ")
    feasible = safety["batch"]["feasible_paths"]
    require(feasible == {**expected, "0->-1": 12}, "unexpected path feasibility")
    require(paths["batch_sha256"] == proof["batch"] and paths["selector_pairs"] == 256
            and len(paths["certificates"]) == paths["rup"] == production["lrat"]["paths"]
            == len(production["lrat"]["certificates"]) == 60
            and production["batch"]["unsat"] == 70
            and steps["symbolic_batch"]["words"] == safety["batch"]["words"] == paths["words"] == 989,
            "missing symbolic coverage")
    require(steps["single_step"]["trials"] == 16 and
            all(regions[name]["words"] == size and regions[name]["steps"] == 16 * size
                for name, size in (("closure", 281), ("adapter", 77), ("batch", 989))),
            "incomplete instruction checks")
    require(safety["caller"]["words"] == 358 and safety["caller"]["failure_edges"] == 32
            and safety["caller"]["guard_paths"] == 11 and safety["caller"]["success"] == 1
            and set(safety["spans"]) == {"batch/1", "batch/8", "slice/1", "slice/8",
                                        "capture", "header", "output", "stack"}
            and safety["caller"]["calls"] == [[lo, min(lo+65535, 1000000)]
                                              for lo in range(0, 1000000, 65535)],
            "different caller schedule")
    require((len(controls["rejected"]), len(steps["controls"]["unicorn"]),
             len(safety["rejected"]), len(integrity["rejected"])) == (16, 13, 17, 33),
            "incomplete negative controls")
    require(set(image_checks["studies"]) == set(STUDIES)
            and len(image_checks["links"]) == 2 * len(STUDIES), "missing timing archives")
    for i, link in enumerate(image_checks["links"]):
        for kind, field in (("slices", "slices"), ("chain", "images")):
            region = link[kind]
            require(production["links"][kind]["image_sha256"] == region["image_sha256"]
                    and region["rebuild_sha256"] == integrity[field][i]["image_sha256"]
                    and region["function_sha256"] == proof["batch"],
                    "rebuilt link differs from timed reference")
    return dict(image_sha256=integrity["image_sha256"], batch_sha256=proof["batch"],
                ofuda=proof["ofuda"], obligations=production["release"]["obligations"],
                modules=proof["total_modules"], reports=proof["total_reports"],
                caller_reports=production["caller"]["lean"]["axiom_reports"],
                memory_words=safety["caller"]["words"] + safety["batch"]["words"],
                typed_effects=steps["symbolic_batch"]["unsat"],
                signed_pages={kind: [r["signed_pages"] for r in integrity[field]]
                              for kind, field in (("slices", "slices"), ("chain", "images"))},
                independent_rup=paths["rup"], original_rup=production["lrat"]["paths"],
                feasible_in_access_model=sum(feasible.values()),
                calls=len(safety["caller"]["calls"]), failure_edges=safety["caller"]["failure_edges"],
                steps=sum(r["steps"] for r in regions.values()), paths=sum(expected.values()),
                studies={name: {k: v for k, v in data.items() if k not in ("builds","blocks")}
                         for name, data in image_checks["studies"].items()})


def checked_summary(*reports):
    """Exercise the joins on the actual checked data, including the last rebuild."""
    summary = bind(*reports)
    rejected = {}
    changes = (
        (0, ("release", "ofuda"), "", "different source evidence"),
        (1, ("integrity", "module_sha256"), "", "different file literal"),
        (1, ("links", -1, "slices", "rebuild_sha256"), "", "rebuilt link differs from timed reference"),
        (2, ("image_sha256",), "", "different chain image"),
        (2, ("single_step", "regions", "adapter", "steps"), 0, "incomplete instruction checks"),
        (3, ("paths", "761->-1"), 0, "independent control paths differ"),
        (3, ("certificates",), {}, "missing symbolic coverage"),
        (4, ("caller", "calls", -1, 1), 999999, "different caller schedule"),
        (4, ("batch", "feasible_paths", "761->761"), 0, "unexpected path feasibility"),
        (5, ("batch",), "", "different batch"),
    )
    for index, keys, replacement, expected in changes:
        modified = list(reports)
        parent = modified[index] = deepcopy(reports[index])
        for key in keys[:-1]:
            parent = parent[key]
        require(parent[keys[-1]] != replacement, "ineffective binding control")
        parent[keys[-1]] = replacement
        try:
            bind(*modified)
        except ValueError as error:
            if str(error) != expected:
                raise
            rejected["/".join(map(str, keys))] = expected
        else:
            raise ValueError("accepted inconsistent evidence " + str(keys))
    return dict(summary, rejected_bindings=rejected)


def attach_architecture(summary, measurements, safety, architecture, image):
    """Join the architecture proofs to the exact verified regions and ABI."""
    if __package__:
        from . import isa_layout, isa_crosscheck
    else:
        import isa_layout
        import isa_crosscheck

    sizes = dict(closure=281, adapter=77, batch=989, thunk=10, handler=91)
    regions = architecture["regions"]
    require(architecture["image_sha256"] == summary["image_sha256"] == safety["image_sha256"]
            and architecture["batch_sha256"] == summary["batch_sha256"] == safety["batch_sha256"],
            "different architecture input")
    require(set(regions) == set(sizes) and all(regions[k]["words"] == regions[k]["unsat"] == n
                                               for k,n in sizes.items()), "missing architecture checks")
    for key in ("batch", "adapter", "closure"):
        require(regions[key]["sha256"] == measurements["integrity"][key+"_sha256"],
                "different architectural region")
    labels = {f"{key}-{i}-{min(i+32,n)-1}" for key,n in sizes.items() for i in range(0,n,32)}
    require(set(architecture["certificates"]) == labels, "incomplete architecture certificates")
    sail = architecture["sail"]
    require(sail["sha256"] == isa_crosscheck.SAIL_SHA256 and sail["words"] == sum(sizes.values())
            and sail["ext"] == regions["batch"]["ext"] == 16, "incomplete Sail comparison")
    require(architecture["stop_pc"] == 0x214c8 and len(architecture["rejected"]) == 13
            and len(architecture["runtime_rejected"]) == 8, "missing architecture controls")
    layout = isa_layout.audit(safety, image)
    return dict(summary, architecture=dict(
        words=sum(sizes.values()), pcode=sum(r["pcode"] for r in regions.values()),
        local_paths=sum(r["local_paths"] for r in regions.values()), certificates=len(labels),
        first_masks=len(sail["first_masks"]), ext=sail["ext"], stop_pc=hex(architecture["stop_pc"]),
        stack_bytes=layout["stack_bytes"], panic_bytes=layout["panic_bytes"],
        separated_pairs=layout["separated_pairs"], operands=layout["operands"], rejected=21)), layout


def attach_relocated(summary, prefix, relocated):
    if __package__:
        from . import isa_relocated
    else:
        import isa_relocated

    prior = summary["architecture"]
    extra = relocated["extension"]
    layout = relocated["layout"]
    for key in ("image_sha256", "batch_sha256"):
        require(relocated[key] == prefix[key] == summary[key], "different relocated input")
    require(extra["sla"] == prefix["sla"] == isa_relocated.sl.SLA
            and extra["sail"] == prefix["sail"]["sha256"] == isa_relocated.rt.cross.SAIL_SHA256
            and prefix["stop_pc"] == isa_relocated.PC[0], "different instruction model")
    require(relocated["words"] == prior["words"] + extra["words"] == 1468
            and extra["words"] == len(isa_relocated.PC)
            and extra["first_masks"] == {str(k): v for k, v in isa_relocated.MASKS.items()}
            and extra["pcode"] == 77 and extra["local_paths"] == 21
            and relocated["kinds"] == isa_relocated.KINDS
            and relocated["boundaries"] == isa_relocated.BOUNDARIES
            and len(extra["rejected"]) == 7 and len(extra["certificate"]) == 2,
            "incomplete counter checks")
    require(layout["stack_bytes"] == prior["stack_bytes"] and layout["separated_pairs"] == 33
            and layout["counter"] == 0x60cd0 and layout["resolver_slot"] == 0x60c00,
            "unbound runtime layout")
    modules = relocated["modules"]
    handler = relocated["handler"]
    require(all(handler.get(k) == v for k, v in isa_relocated.rt.handler_inventory().items())
            and handler["sha256"] == prefix["regions"]["handler"]["sha256"]
            and len(handler["rejected"]) == 6, "unbound handler trace")
    require(set(modules) == set(isa_relocated.PRINTS) and
            all(len(modules[k]["theorems"]) == len(names.split())
                for k, (_, names) in isa_relocated.PRINTS.items()), "incomplete relocation proof")
    return dict(summary, relocated=dict(
        words=relocated["words"], pcode=prior["pcode"] + extra["pcode"],
        local_paths=prior["local_paths"] + extra["local_paths"],
        certificates=prior["certificates"] + 1, rejected=prior["rejected"] + 7 + 6,
        handler=handler,
        separated_pairs=layout["separated_pairs"], kinds=relocated["kinds"],
        boundaries=relocated["boundaries"], lean=relocated["lean"],
        reports=sum(len(v["theorems"]) for v in modules.values())))


def run(output, label, script, *args):
    # Separate process for each solver context. Never import evidence as code.
    runner = ["bash"] if script.endswith(".sh") else [sys.executable, "-OB"]
    cmd = [*runner, HERE / script, *args]
    result = subprocess.run(cmd, stdout=subprocess.PIPE, check=True, env=dict(os.environ, PYTHON=sys.executable))
    report = json.loads(result.stdout)
    write(output / (label + ".json"), report)
    return report


def qualify(evidence, tools, lean_bin, output, sail=None):
    output.mkdir()
    candidate, repeat = roots(evidence)[:2]
    image = candidate / "chain/measure"
    proof = output / "proof"
    primary = run(output, "production", "payment_verify.sh",
                  "--collected", evidence / "niuepay-leading",
                  "--machine", evidence / "niuepay-machine",
                  "--study", evidence / "niuepay-range-checks",
                  "--previous", evidence / "niuepay-valid-first-rust",
                  "--candidate", candidate, "--repeat-archive", repeat,
                  "--delta-archive", evidence / "7f2d9dfc-delta-arm/validation",
                  "--tools", tools, "--lean-bin", lean_bin, "--direct", proof,
                  "--solver-timeout", "600", "--require-faster")
    timings = measurements(evidence, proof)
    write(output / "measurements.json", timings)
    controls = run(output, "controls", "linked_controls.sh", "--image", image,
                   "--proof", proof, "--lean-bin", lean_bin)
    steps = run(output, "steps", "isa_crosscheck.py", "--image", image, "--mutations")
    paths = run(output, "paths", "isa_crosscheck_paths.py", "--image", image,
                "--cadical", lean_bin / "cadical", "--proof", output / "isa-paths")
    safety = run(output, "safety", "isa_crosscheck.py", "--safety", "--image", image, "--mutations")
    summary = checked_summary(primary, timings, steps, paths, safety, controls)
    if sail is not None:
        arch = run(output, "architecture", "isa_sleigh.py", "--image", image,
                   "--sail", sail, "--mutations", "--proof", output / "arch-proofs",
                   "--cadical", lean_bin / "cadical")
        summary, layout = attach_architecture(summary, timings, safety, arch, image)
        write(output / "layout.json", layout)
        relocated = run(output, "relocated", "isa_relocated.py", "--image", image,
                        "--sail", sail, "--mutations", "--proof", output / "counter-proof",
                        "--output", output / "relocation", "--lean-bin", lean_bin,
                        "--cadical", lean_bin / "cadical")
        summary = attach_relocated(summary, arch, relocated)
    write(output / "summary.json", summary)
    return summary


def relink(evidence):
    """Rebuild both grouped links without executing the retained programs."""
    from tempfile import TemporaryDirectory
    import core_binding
    compiler,linker = compile_commands(True)
    versions = {exe:subprocess.check_output([exe,"--version"],text=True).splitlines()[0]
                for exe in ("clang","rustc")}
    report = dict(versions=versions)
    for kind in ("chain","slices"):
        expected = blocked.matched.inputs(kind,blocked.BUILD)
        archive = evidence/"niuepay-vector"/kind
        with TemporaryDirectory(prefix="grouped-rebuild-") as scratch:
            folder = Path(scratch)/kind
            folder.mkdir()
            (folder/"kernel.c").write_bytes(blocked.kernel(evidence))
            for name in ("main.rs","oracles.rs","selfcheck.rs","timing.rs"):
                (folder/name).write_bytes(core_binding.read_regular(archive/name,0x80000,"invalid driver"))
            pins = dict(kind=kind,inputs=expected)
            for stage,command in (("sources",compiler),("object",linker)):
                arm.run_checker("reconciliation/study_reports",["relink-"+stage],
                                   [arm.encoded(pins),arm.encoded(PLAN)],trailing=[folder])
                subprocess.run(command,check=True,cwd=folder)
            rebuilt = blocked.matched.image(folder,blocked.BUILD)
            images = [arm.compare_images(evidence/base/kind/"measure",folder/"measure")
                      for base in ("niuepay-vector","niuepay-vector-rebuild")]
            # Preserve field order in the published comparison and input ledgers.
            record = dict(pins,images=images,rebuilt=rebuilt,batch=blocked.BUILD.batch[kind],
                          compiler=compiler,linker=linker)
            raw = json.dumps(record,separators=(",",":"),allow_nan=False).encode()
            report[kind] = json.loads(arm.run_checker("reconciliation/study_reports",["relink"],
                                                        [raw,arm.encoded(PLAN)]))
    return report


def study_report(mode, **observations):
    # The host opens authenticated archives and supplies the independent
    # benchmark gate. Only the checkout provides the plan and native code.
    return json.loads(arm.run_checker("reconciliation/study_reports", [mode],
                                        [arm.encoded(observations), arm.encoded(PLAN)]))


def validate(report, *, images=IMAGES):
    return study_report("validate", trial=report, images=images)


def failures(blocks):
    return study_report("failures", trial=dict(blocks=blocks))


def consistency(evidence, output=None):
    trials, prior = {}, set()
    images = json.loads(arm.run_checker(IMAGE_FIELDS, ["pins", LINKS], ()))
    for name in PLAN["standard"]:
        pair = [evidence / ("niuepay-" + name + suffix) for suffix in ("", "-rebuild")]
        samples = STUDIES[name][0] if name in STUDIES else order_gate.STANDARD
        trials[name] = order_gate.replay(*pair, samples=samples, prior_windows=prior)
    report = study_report("history", trials=trials,
                          images=[images[i:i+2] for i in range(0, len(images), 2)])
    if output:
        for name, trial in trials.items():
            write(output / (name + ".json"), trial)
        write(output / "consistency.json", report)
    return report


def grouped(evidence, output=None, *, replicas=False, study=None):
    prior, trials, links = set(), [], []
    directories = [evidence / ("niuepay-" + name) for name in PLAN["history"]]
    mode, names = "grouped", PLAN["history"]
    if replicas:
        mode = "replicas" if study is None else "fresh"
        names = PLAN["replica_labels"]
        current = study if study is not None else evidence / "niuepay-continuous"
        for suffix in ("", "-rebuild"):
            before = evidence / ("niuepay-vector" + suffix)
            after = current.with_name(current.name + suffix)
            links.append({k: arm.compare_images(before/k/"measure", after/k/"measure")
                          for k in ("slices", "chain")})
        directories.extend((current, current.with_name(current.name + "-repeat")))
    for path in directories:
        trials.append(blocked.compare(evidence, path, prior_windows=prior))
    report = study_report(mode, trials=trials, unique=len(prior), links=links,
                          checks=[blocked.consistent(trial) for trial in trials])
    if output:
        for name, trial in zip(names, trials, strict=True):
            write(output / (name + ".json"), trial)
        write(output / "summary.json", report)
    return report


def study_controls():
    """Observe the production timing reader and the independent benchmark gate."""
    checker = "reconciliation/grouped_reports"
    trials = arm.run_checker(checker, ["requests"], [arm.encoded(PLAN)])
    rows = []
    identity = None
    for action, trial, images in json.loads(trials):
        blocks = trial["blocks"]
        try:
            if action == "gate":
                # JSON has no NaN or infinity. Decode only the two ratios
                # inspected by the original benchmark for each clock.
                for record in blocks.values():
                    for clock in ("wall", "cpu"):
                        metric = record["diagnostic"][clock]
                        for key in ("rust_first", "makoto_first"):
                            metric[key] = float(metric[key])
                rows.append(blocked.consistent(trial))
            elif action == "failures":
                rows.append(len(failures(blocks)))
            elif action == "changed":
                rows.append([failures(blocks), blocked.consistent(trial)])
            else:
                report = validate(trial, images=images)
                if action == "orders":
                    identity = report["identity"]
                    order = report["execution_order"]
                    rows.append([order["wall"]["rust_first"]["passed"], order["cpu"]["makoto_first"]["passed"]])
                elif action == "identity":
                    rows.append(identity is not None and report["identity"] != identity)
                else:
                    rows.append(report["misses"])
        except ValueError as error:
            rows.append(str(error))
    return arm.run_checker(checker, ["check"], [arm.encoded(rows)]).decode()


GROUPED_PRINTS = json.loads((HERE / "grouped_project/prints.json").read_bytes())


def grouped_material(evidence, *, sources=False):
    """Shared by the segmented proofs and the grouped qualification."""
    option = "--sources-only" if sources else "--source-only"
    cmd = ["sh", HERE / "vector_verify.sh", "--evidence", evidence, option]
    raw = subprocess.check_output(cmd, env=dict(os.environ, PYTHON=sys.executable))
    result = json.loads(raw)
    return {k: v.encode() for k, v in result.items()} if sources else result


def grouped_observations(action, evidence, dest, sail=None, proofs=None):
    """Supply benchmark, Mach-O and live solver observations to the native driver."""
    from tempfile import TemporaryDirectory
    import core_binding
    if __package__:
        from . import (vector_entry, vector_step, vector_commit,
                       vector_scalar, vector_caller, vector_isa,
                       vector_segments, vector_chain, vector_fields)
    else:
        import vector_entry
        import vector_step
        import vector_commit
        import vector_scalar
        import vector_caller
        import vector_isa
        import vector_segments
        import vector_chain
        import vector_fields

    def save(name, data):
        if not isinstance(data, bytes):
            data = json.dumps(data, separators=(",", ":"), allow_nan=False).encode()
        with (dest / name).open("xb") as f:
            f.write(data)

    if action == "kernel":
        cmd = ["bash", HERE / "adaptive_rows.sh", evidence / "niuepay-machine", "--accepted", "collected"]
        report = subprocess.check_output(cmd, env=dict(os.environ, PYTHON=sys.executable))
        save("original", json.loads(report))
        save("kernel", blocked.kernel(evidence))
        return
    if action == "regions":
        images = []
        for suffix in ("", "-rebuild"):
            for kind in ("chain", "slices"):
                image = evidence/("niuepay-vector"+suffix)/kind/"measure"
                digest, bodies = vector_isa.regions(image, kind)
                for key in ("batch", "scalar"):
                    save(key+str(len(images)), bodies[key][1])
                images.append(digest)
        save("images", images)
        return

    kind = action
    image = evidence/"niuepay-vector"/kind/"measure"
    for i, suffix in enumerate(("", "-rebuild")):
        path = evidence/("niuepay-vector"+suffix)/kind/"measure"
        raw = core_binding.read_regular(path, 0x100000, "grouped binary")
        require(sha256(raw).hexdigest() == IMAGES[i][kind], "changed grouped image")
        controls = blocked.rust_control(evidence/"niuepay-collected"/kind/"measure", path, kind)
        with TemporaryDirectory() as scratch:
            copy = Path(scratch)/"measure"
            copy.write_bytes(raw)
            linked, start, batch, frame = vector_entry.load_image(copy, kind)
            if kind == "chain":
                vector_caller._bind(linked, batch)
                vector_caller._canonical(raw)
                vector_caller._constants(linked)
            base, scalar = linked.symbol("_mk_fn7")
        info = [kind, i, start, base, frame, controls]
        if i:
            info.append(arm.compare_images(image, path))
        for label, data in (("link", info), ("image", raw), ("batch", batch), ("scalar", scalar)):
            save(label+str(i), data)

    paths, other = json.loads((dest/"requests").read_bytes())
    checkers = dict(entry=vector_entry.audit, step=vector_step.audit, commit=vector_commit.audit,
                    scalar=vector_scalar.audit, result=vector_scalar.audit_result,
                    selector=vector_scalar.audit_selector, caller=vector_caller.audit)
    calls = dict(execution=lambda: vector_segments.batches(image, kind),
                 fields=lambda: vector_fields.audit(image, kind, sail, mutations=True),
                 isa=lambda: vector_isa.audit(image, kind, sail, proofs/kind),
                 caller_isa=lambda: vector_caller.audit_isa(image, kind, sail, proofs/"caller"),
                 retail=lambda: vector_segments.replay(image),
                 fixture=lambda: vector_chain.audit(image, kind, mutations=True))
    reports = {"paths": {name: checkers[name](image, kind, mutations=True) for name in paths}}
    reports.update((name, calls[name]()) for name in other)
    save("reports", reports)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--grouped-observe"]:
        parser = argparse.ArgumentParser()
        parser.add_argument("action", choices=("kernel", "regions", "chain", "slices"))
        parser.add_argument("evidence", type=Path)
        parser.add_argument("dest", type=Path)
        parser.add_argument("sail", type=Path, nargs="?")
        parser.add_argument("proofs", type=Path, nargs="?")
        grouped_observations(**vars(parser.parse_args(sys.argv[2:])))
        raise SystemExit
    if sys.argv[1:] == ["--controls"]:
        print(study_controls())
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--relink", action="store_true", help="rebuild both grouped links without timing")
    modes.add_argument("--consistency", action="store_true", help="replay all five collected studies")
    modes.add_argument("--grouped", action="store_true", help="replay both retained grouped studies")
    modes.add_argument("--replicas", action="store_true", help="check four grouped studies and links")
    parser.add_argument("--study", type=Path, help="use a fresh replication pair with --replicas")
    parser.add_argument("--sail", type=Path, help="include external architecture checks using instrs64.sail")
    parser.add_argument("--evidence", type=Path, required=True)
    for key in ("tools", "lean-bin", "output"):
        parser.add_argument("--" + key, type=Path)
    args = parser.parse_args()
    if args.study and not args.replicas:
        parser.error("--study requires --replicas")
    if args.relink:
        if args.tools or args.lean_bin or args.sail or args.output:
            parser.error("--relink takes only --evidence")
        print(json.dumps(relink(args.evidence),indent=2))
        raise SystemExit
    if args.grouped or args.replicas or args.consistency:
        if args.tools or args.lean_bin or args.sail:
            parser.error("the timing checks need only the archives")
        if args.replicas and not args.output:
            parser.error("--replicas requires --output")
        if args.output:
            args.output.mkdir()
        if args.consistency:
            report = consistency(args.evidence, args.output)
        else:
            report = grouped(args.evidence, args.output, replicas=args.replicas, study=args.study)
        passed = report["consistent"]
    else:
        if not (args.tools and args.lean_bin and args.output):
            parser.error("full qualification requires --tools, --lean-bin and --output")
        report = qualify(args.evidence, args.tools, args.lean_bin, args.output, args.sail)
        passed = all(report["studies"][k]["joint"] == 36 for k in ("collected-600", "collected-arch"))
    print(json.dumps(report, indent=2, allow_nan=False))
    if not passed:
        raise SystemExit(2)
