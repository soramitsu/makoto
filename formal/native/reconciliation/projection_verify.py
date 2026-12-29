#!/usr/bin/env python3
"""Build capture, generator, projection and linked proof extensions from trusted local sources."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import stack_verify as base
else:
    import stack_verify as base

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import checker_path, encoded as compact, run_checker
sys.path.pop(0)

require, expect, verify = base.require, base.expect, base.verify
encoded, digest = base.arm.encoded, base.caller.base.mixes.digest
SERIES = HERE / "proof_series"
PLAN = json.loads((SERIES / "modules.json").read_bytes())
IMAGES = ("refill", "push", "bridge", "lifetime")


def linked(stage, path, *, controls=False):
    require(stage in IMAGES, "unknown linked image stage")
    require(path.is_file() and not path.is_symlink(), "missing or indirect image")
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
               BOUNDARY_BINDINGS=str(checker_path("reconciliation/boundary_bindings")))
    if stage == "lifetime":
        for pkg in ("acquire_words", "lifetime_words"):
            env[pkg.upper()] = str(checker_path("reconciliation/" + pkg))
    command = ["bash", HERE / (stage + "_image.sh"), "--image", path]
    if controls:
        command.append("--controls")
    result = subprocess.run(command, env=env, capture_output=True)
    require(result.returncode == 0, result.stderr.decode().strip() or "invalid " + stage + " image")
    record = json.loads(result.stdout)
    return record["controls"] if controls else record


def measured(stage, run, *, controls=False):
    require(stage in ("capture", "seed"), "unknown measured image stage")
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
               MEASURED_CODE=str(checker_path("reconciliation/measured_code")))
    script = "capture_code.sh" if stage == "capture" else "seed_image.sh"
    command = ["bash", HERE / script, "--run", run]
    if controls:
        command.append("--controls")
        if stage == "capture":
            env["CAPTURE_ROWS"] = str(checker_path("reconciliation/capture_rows"))
    result = subprocess.run(command, env=env, capture_output=True)
    require(result.returncode == 0, result.stderr.decode().strip() or "invalid " + stage + " image")
    record = json.loads(result.stdout)
    return record["controls"] if controls and stage == "seed" else record


def boundary(image, run=None):
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
               BOUNDARY_BINDINGS=str(checker_path("reconciliation/boundary_bindings")))
    command = ["bash", HERE / "boundary_image.sh", "--image", image]
    if run is None:
        command.append("--controls")
    else:
        for name in ("bounded_words", "timed_closure"):
            env[name.upper()] = str(checker_path("reconciliation/" + name))
        command.extend(["--run", run])
    result = subprocess.run(command, env=env, capture_output=True)
    require(result.returncode == 0, result.stderr.decode().strip() or "invalid bounded caller")
    return json.loads(result.stdout)


def native(mode, stage, request, *data):
    try:
        return run_checker("reconciliation/proof_series", [mode, stage], [compact(request), *data])
    except ValueError as exc:
        require(False, f"{stage} {mode}: {exc}")


def capture_path(stack):
    return stack / "caller/arm/validation/delta-run"


def seed_path(capture):
    return capture_path(capture / "stack")


def run_path(projection):
    return seed_path(projection / "seeded/capture")


def separate_rebuild(archive, rebuilt):
    require(not rebuilt.resolve().is_relative_to(archive.resolve()),
            "supply a trusted rebuild outside the archive")


def generate(stage, image, previous=None):
    """Keep the independent linked-image decoders as the observation source."""
    words = {}
    machine = None
    if stage == "capture":
        machine = measured(stage, capture_path(previous))
    elif stage == "seed":
        machine = measured(stage, seed_path(previous))
    elif stage == "boundary":
        words, machine = boundary(image, run_path(previous))
    elif stage in IMAGES:
        machine = linked(stage, image)
        if stage == "refill":
            words = {k: machine[k] for k in ("setup", "body", "table")}
        if stage == "push":
            words = {"words": machine["words"]}
    emitted = {}
    if words or stage in ("capture", "seed"):
        name = "CaptureCode" if stage == "capture" else stage.title() + "Image"
        inputs = {k.upper(): v for k, v in words.items()} if words else machine
        template = (HERE / (name + ".lean.in")).read_bytes()
        emitted[name] = native("render", stage, inputs, template)
    return base.caller.sources(PLAN[stage]["modules"], emitted), machine


def report(archive, out, modules=None, machine=None, *, stage="projection"):
    if modules is None:
        modules, machine = generate(stage, None)
    plan = PLAN[stage]
    require(modules.keys() == plan["modules"].keys(), "different proof modules")
    files = verify.inventory(out)
    observations = {}
    for name, (ns, targets) in plan["modules"].items():
        observations[name] = dict(namespace=ns, printed=targets,
                                  source=sha256(modules[name]).hexdigest(),
                                  log=(out / (name + ".log")).read_text())
    inputs = dict(parent=plan["parent"], previous=verify.inventory(archive / "proof"),
                  files=files, modules=observations, machine=machine)
    return json.loads(native("report", stage, inputs))


def build(archive, out, lean_bin, jobs, objdump=None, *, stage="projection", image=None):
    require(not out.exists(), "choose a fresh proof directory")
    if stage == "capture":
        base.build(archive / "caller", out, lean_bin, jobs, objdump)
    else:
        parent = PLAN[stage]["parent"]
        earlier = PLAN[parent]["parent"]
        build(archive / ("seeded" if earlier == "seed" else earlier), out, lean_bin, jobs,
              objdump, stage=parent, image=image)
    require(verify.inventory(out) == verify.inventory(archive / "proof"), "different prior rebuild")
    modules, machine = generate(stage, image, archive)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PLAN[stage]["modules"])
    result = report(archive, out, modules, machine, stage=stage)
    (out / (stage + "-report.json")).write_bytes(encoded(result))
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=["capture", "seed", "projection", "boundary", *IMAGES], default="projection")
    for key in ("archive", "output", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--image", type=Path, help="fresh project file from boundary_probe.sh")
    p.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    p.add_argument("--objdump", type=Path, help="trusted llvm-objdump")
    args = p.parse_args()
    if args.stage in ("boundary", *IMAGES) and not args.image:
        p.error("linked extensions require --image")
    r = build(args.archive, args.output, args.lean_bin, args.jobs, args.objdump,
              stage=args.stage, image=args.image)
    print("Additional modules", len(r["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in r["modules"].values()))
