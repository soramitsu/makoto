#!/usr/bin/env python3
"""Verify the compiled batch and compare it to the same matched Rust control.

The timing reader intentionally retains misses. Use --require-faster for
a separate performance gate. Only the explicitly supplied tools are run.
For the residual build, keep --previous at niuepay-valid-first-rust and
add --residual --candidate niuepay-residual. Supply --payment-first
niuepay-payment-first to compare both complete linked text sections too.
Use --leading niuepay-residual with --candidate niuepay-leading to
verify the two reordered loads against the complete residual links.
Use --collected niuepay-leading with --candidate niuepay-collected for
the collected-first fee loads. --repeat-archive checks both timed builds
against the same verified sections and applies the gate to all 36 blocks.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import adaptive_verify as base
else:
    import adaptive_verify as base

arm, require = base.arm, base.require
payment = base.payment_first
LINKS = "reconciliation/payment_links"
matched = payment.matched
PAYMENT, RESIDUAL, LEADING = "payment-first", "residual", "leading"
COLLECTED = "collected"
IMAGES = {
    COLLECTED: "b4199e4afda2724dc80dbb2f1f7f5562a9a0cc3a167855d5a600a8e22bce6052",
    "valid-first": "66c8101b727a4b7c2696a4d4f27c14a17133cac3e0dd6b78a695c1bcb0844303",
    PAYMENT: "c8f6282e768df4bd882f6a4e731da33c35c91eb9bc7d10c7dda39440c43b484a",
    LEADING: "1af12549c15987e8699567d90da69272d536b8147b5d218d3bf3c595a27182de",
    RESIDUAL: "95b44405fb4e0f9735f84edc117db80cd1b84f77005cae5baf7a0cfaba27b74c",
}


def rust_code(image):
    start, code = arm.unique(image, "_4main6corpus10ref_record")
    require(len(code) == 1101 * 4, "different Rust instructions")
    return start, code


def compare_rust(old, new):
    """Only outgoing bounds-panic calls should move when the C body shrinks."""
    a, before = rust_code(arm.Image(old / "measure"))
    b, after = rust_code(arm.Image(new / "measure"))
    require(a == b, "Rust control moved")
    return json.loads(arm.run_checker(LINKS, ["rust"], [before, after]))


def text_edits(kind, before, after, offset):
    """Compare the entire measured text using the batch-relative byte offset."""
    return json.loads(arm.run_checker(LINKS, [kind], [before, after], trailing=[str(offset)]))


def compare_payment(previous, candidate, *, name=RESIDUAL):
    """Bind each text comparison to the two measured links without using timings."""
    reports = {}
    for kind in ("slices", "chain"):
        def read(folder, name, build):
            digest = matched.image(folder / kind, build)
            require(kind != "chain" or digest == IMAGES[name], "changed measured closure")
            image = arm.Image(folder / kind / "measure")
            require(sha256(image.data).hexdigest() == digest, "measured image changed while reading")
            section = image.text
            text = image.data[section.offset:section.offset + section.size]
            require(sha256(text).hexdigest() == build.text[kind], "different measured instructions")
            return image, text, image.symbol(arm.SYMBOL)[0]

        if name == COLLECTED:
            before, old, start = read(previous, LEADING, base.leading.BUILD)
            after, new, dest = read(candidate, COLLECTED, base.collected.BUILD)
        elif name == LEADING:
            before, old, start = read(previous, RESIDUAL, base.residual.BUILD)
            after, new, dest = read(candidate, LEADING, base.leading.BUILD)
        else:
            before, old, start = read(previous, PAYMENT, payment.BUILD)
            after, new, dest = read(candidate, RESIDUAL, base.residual.BUILD)
        require(before.text == after.text and start == dest, "changed code layout")
        require(rust_code(before) == rust_code(after), "Rust loop differs from payment-first")
        report = text_edits(name, old, new, start - before.text.addr)
        reports[kind] = dict(report, rust_sha256=payment.BUILD.rust[kind])
    return reports


def caller_report(study, previous, old, candidate, new, lean_bin, name=PAYMENT):
    reference = arm.extract_caller(study / "base/measure", arm.CALLER_LINKS["fixtures"][0][1:])
    family, controls = {}, {}
    for key, folder, info, build in ((arm.BEFORE, previous, old, "valid-first"),
                                     (arm.AFTER, candidate, new, name)):
        require(info["images"]["chain"] == IMAGES[build], "changed measured closure")
        c = arm.extract_caller(folder / "chain/measure", (IMAGES[build], info["batch"], 544))
        plan = arm.adapter_project(c.adapter, c.batch, c.bridge)
        require(plan["frame_bytes"] == 160, "changed adapter frame")
        family[key] = c
        edits = arm.adapter_project(c.adapter, c.batch, c.bridge, controls=True)
        inputs = arm.encoded([c.packet(), reference.packet(), edits])
        controls[key] = json.loads(arm.run_checker(arm.TIMED, ["caller-controls"], [inputs]))
    x, y = family[arm.BEFORE], family[arm.AFTER]
    require((x.first, x.adapter, x.batch, x.bridge, x.closure[:-4]) ==
            (y.first, y.adapter, y.batch, y.bridge, y.closure[:-4]) and x.panic-y.panic == 76,
            "unexpected relocation")
    linked = {"first": y.first, "adapter": y.adapter, "batch": y.batch, "panic": y.panic,
              "closure_sha256": sha256(y.closure).hexdigest(),
              "adapter_sha256": sha256(y.bridge).hexdigest(), "batch_sha256": new["batch"],
              "image_sha256": new["images"]["chain"]}
    return {"stack_bytes": 880, "controls": controls, "linked": linked,
            "lean": arm.replay_caller(arm.caller_source(y, x), lean_bin)}


def bind_call(proof, name, release, row, symbolic, lrat, linked):
    """The certificate, cut interpreter and path checks must describe the same call."""
    data = base.verify.encoded([proof, name, release, row, symbolic, lrat, linked, IMAGES[name]])
    arm.run_checker(LINKS, ["call"], [data])


def bind_repeat(candidate, repeat, first, second):
    """Compare mapped sections, then bind both images and the common kernel."""
    links = {kind: base.verify.compare_images(candidate / kind / "measure", repeat / kind / "measure")
             for kind in ("chain", "slices")}
    arm.run_checker(LINKS, ["repeat"], [base.verify.encoded([first, second, links])])
    return links


def faster(result):
    timing = {key: result[key] for key in ("timing", "paired_timing") if key in result}
    return json.loads(arm.run_checker(LINKS, ["faster"], [base.verify.encoded(timing)]))


def audit(machine, study, previous, candidate, delta_archive, tools, lean_bin, *,
          residual=False, payment_first=None, leading=None, collected=None, direct=None,
          repeat_archive=None, solver_timeout=60):
    require(type(solver_timeout) is int and 0 < solver_timeout <= 3600, "invalid solver timeout")
    choices = sum((residual, leading is not None, collected is not None))
    require(direct is None or choices, "no direct proof for payment-first")
    require(choices <= 1, "select a single build")
    require(residual or payment_first is None, "--payment-first requires --residual")
    require(base.room_chain.files(tools, base.TOOLS) == base.TOOLS, "need trusted frozen compilers")
    name, build = (RESIDUAL, base.residual.BUILD) if residual else (PAYMENT, payment.BUILD)
    if leading is not None:
        name, build = LEADING, base.leading.BUILD
    if collected is not None:
        name, build = COLLECTED, base.collected.BUILD
    root = machine / name
    seen = set()
    old = matched.replay(previous, seen=seen)
    result = {"previous": old, "release": base.release(root, name)}
    if repeat_archive is not None:
        pair = payment.compare(candidate, repeat_archive, build, exclude=seen)
        new, second = pair["archives"]
        result["repeat_links"] = bind_repeat(candidate, repeat_archive, new, second)
        result["paired_timing"] = pair
    else:
        new = matched.replay(candidate, build, seen=seen)
    result["timing"] = new
    prior = {COLLECTED: LEADING, LEADING: RESIDUAL, RESIDUAL: PAYMENT, PAYMENT: "valid-first"}[name]
    if prior != "valid-first":
        result["goals_from"] = {"build": prior, "ofuda": base.release(machine / prior, prior)["ofuda"]}
    result["goals"] = base.goals(machine, prior, name)
    if leading is not None:
        result["residual_comparison"] = compare_payment(leading, candidate, name=name)
    if collected is not None:
        result["leading_comparison"] = compare_payment(collected, candidate, name=name)
    if payment_first is not None:
        result["payment_first_comparison"] = compare_payment(payment_first, candidate)
    with TemporaryDirectory(prefix="payment-proof-") as tmp, ThreadPoolExecutor(3) as pool:
        if direct is None:
            induction = pool.submit(base.verify.delta_proof, delta_archive, Path(tmp) / "proof", lean_bin,
                                    induction=True)
        calling = pool.submit(caller_report, study, previous, old, candidate, new, lean_bin, name)
        replay = pool.submit(base.verify.replay, root.resolve(), tools.resolve(), Path(tmp), {})
        program = arm.linked(candidate / "chain/measure")
        report = base.adaptive_proof.verify_body(program, timeout_ms=solver_timeout * 1000)
        require(report["sha256"] == new["batch"] and report["frame_bytes"] == 544,
                "wrong batch binding")
        result["batch"] = report
        result["controls"] = base.adaptive_proof.controls(program, timeout_ms=solver_timeout * 1000)
        result["core_row"] = base.core_rows(machine, root / "core-rows", mutations=True,
                                                 names=(name,))[name]
        result["lrat"] = base.adaptive_proof.lrat_audit(program, root / "lrat", mutations=True)
        require(result["lrat"]["paths"] == sum(sum(row.values()) for row in report["paths"].values()),
                "different path inventory")
        result["caller"] = calling.result()
        result["replay"] = replay.result()
        if direct is None:
            result["induction"] = induction.result()
        else:
            command = ["sh", arm.CALLER_DIR / "linked_verify.sh", "--machine", machine,
                       "--archive", delta_archive, "--image", candidate / "chain/measure",
                       "--output", direct, "--lean-bin", lean_bin]
            if name != RESIDUAL:
                command.append("--" + name)
            env = dict(os.environ, PYTHON=sys.executable,
                       TIMED_CLOSURE=str(arm.checker_path(arm.TIMED)),
                       MAKOTO_IMAGE_READER=str(arm.checker_path("image")),
                       MAKOTO_PROJECTION=str(arm.checker_path("reconciliation/projection")))
            subprocess.run(command, check=True, env=env, stdout=sys.stderr)
            result["induction"] = json.loads((direct / "linked.json").read_bytes())
            bind_call(result["induction"], name, result["release"], result["core_row"],
                      report, result["lrat"], result["caller"]["linked"])
        result["shared_core"] = base.shared_core(machine, delta_archive,
                                                  result["induction"]["delta_core"], (name,))
        result["links"] = {}
        for kind in ("slices", "chain"):
            link = base.relink(candidate / kind)
            require(link["image_sha256"] == new["images"][kind] and
                    link["function_sha256"] == report["sha256"], "unbound relink")
            link["rust_edits"] = compare_rust(previous / kind, candidate / kind)
            result["links"][kind] = link
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("machine", "study", "previous", "candidate", "delta-archive", "tools", "lean-bin"):
        parser.add_argument("--" + key, type=Path, required=True)
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument("--leading", type=Path, metavar="RESIDUAL",
                         help="verify kind-first loads against both residual links")
    variant.add_argument("--collected", type=Path, metavar="LEADING",
                         help="verify the collected and scheduled fee loads against both leading links")
    parser.add_argument("--repeat-archive", type=Path, help="bind a second build and gate all 36 blocks")
    variant.add_argument("--residual", action="store_true", help="verify the residual-credit build")
    parser.add_argument("--payment-first", type=Path, help="compare both links with this payment-first archive")
    parser.add_argument("--solver-timeout", type=int, default=60, metavar="SECONDS",
                        help="wall time for each Z3 query (1 to 3600, default 60)")
    parser.add_argument("--direct", type=Path, metavar="OUTPUT",
                        help="also rebuild the linked Lean call proof in a fresh directory")
    parser.add_argument("--require-faster", action="store_true")
    args = vars(parser.parse_args())
    if args["payment_first"] and not args["residual"]:
        parser.error("--payment-first requires --residual")
    if args["direct"] and not (args["residual"] or args["leading"] or args["collected"]):
        parser.error("--direct needs --residual, --leading or --collected")
    gate = args.pop("require_faster")
    result = audit(**args)
    print(json.dumps(result, sort_keys=True, indent=2))
    if gate and not faster(result):
        raise SystemExit(2)


if __name__ == "__main__":
    main()
