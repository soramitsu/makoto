#!/usr/bin/env python3
"""Verify payment-first or residual credit against the same matched Rust control.

The timing reader intentionally retains misses. Use --require-faster for
a separate performance gate. Only the explicitly supplied tools are run.
For the residual build, keep --previous at niuepay-valid-first-rust and
add --residual --candidate niuepay-residual. Supply --payment-first
niuepay-payment-first to compare both complete linked text sections too.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

if __package__:
    from . import adaptive_verify as base, adaptive_core, adaptive_induction, adaptive_lrat
else:
    import adaptive_verify as base
    import adaptive_core
    import adaptive_induction
    import adaptive_lrat

caller, arm, require = base.caller, base.arm, base.require
payment = base.payment_first
matched = payment.matched
PAYMENT, RESIDUAL = "payment-first", "residual"
IMAGES = {
    "valid-first": "66c8101b727a4b7c2696a4d4f27c14a17133cac3e0dd6b78a695c1bcb0844303",
    PAYMENT: "c8f6282e768df4bd882f6a4e731da33c35c91eb9bc7d10c7dda39440c43b484a",
    RESIDUAL: "95b44405fb4e0f9735f84edc117db80cd1b84f77005cae5baf7a0cfaba27b74c",
}


def rust_words(image):
    start, code = caller.driver.unique(image, "_4main6corpus10ref_record")
    return start, struct.unpack("<1101I", code)


def compare_rust(old, new):
    """Only outgoing bounds-panic calls should move when the C body shrinks."""
    a, before = rust_words(arm.Image(old / "measure"))
    b, after = rust_words(arm.Image(new / "measure"))
    require(a == b, "Rust control moved")
    edits = [j for j, (x, y) in enumerate(zip(before, after, strict=True)) if x != y]
    require(edits == list(range(1051, 1101, 7)), "different Rust instructions")
    for j in edits:
        require(before[j] >> 26 == after[j] >> 26 == 0x25 and before[j] - after[j] == 19,
                "unexpected Rust call relocation")
    return edits


def residual_edits(before, after, offset):
    """The only edits in __text must be the seven rescheduled batch words."""
    require(len(before) == len(after) and 0 <= offset <= len(before) - 989*4
            and offset % 4 == 0, "unexpected batch extent")
    changes = [j for j, (x, y) in enumerate(zip(before, after, strict=True)) if x != y]
    words = sorted({(j-offset)//4 for j in changes})
    require(words == list(range(837, 844)), "unexpected linked text edits")
    return {"batch_words": words, "changed_bytes": len(changes)}


def compare_payment(previous, candidate):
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

        before, old, start = read(previous, PAYMENT, payment.BUILD)
        after, new, dest = read(candidate, RESIDUAL, base.residual.BUILD)
        require(before.text == after.text and start == dest, "changed code layout")
        require(rust_words(before) == rust_words(after), "Rust loop differs from payment-first")
        report = residual_edits(old, new, start - before.text.addr)
        reports[kind] = dict(report, rust_sha256=payment.BUILD.rust[kind])
    return reports


def caller_report(study, previous, old, candidate, new, lean_bin, name=PAYMENT):
    reference = caller.extract(study / "base/measure", caller.FIXTURES["base"])
    family, controls = {}, {}
    for key, folder, info, build in ((caller.BEFORE, previous, old, "valid-first"),
                                     (caller.AFTER, candidate, new, name)):
        require(info["images"]["chain"] == IMAGES[build], "changed measured closure")
        c = caller.extract(folder / "chain/measure", (IMAGES[build], info["batch"], 544))
        caller.compare(c, reference)
        caller.bind(struct.unpack("<281I", c.closure), c)
        plan = caller.wrapper.project(c.adapter, c.batch, c.bridge)
        require(plan["frame_bytes"] == 160, "changed adapter frame")
        family[key] = c
        controls[key] = caller.controls(c, reference)
    x, y = family[caller.BEFORE], family[caller.AFTER]
    require((x.first, x.adapter, x.batch, x.bridge, x.closure[:-4]) ==
            (y.first, y.adapter, y.batch, y.bridge, y.closure[:-4]) and x.panic-y.panic == 76,
            "unexpected relocation")
    return {"stack_bytes": 880, "controls": controls,
            "lean": caller.replay(caller.lean_source(family), lean_bin)}


def audit(machine, study, previous, candidate, delta_archive, tools, lean_bin, *,
          residual=False, payment_first=None):
    require(residual or payment_first is None, "--payment-first requires --residual")
    require(base.room_chain.files(tools, base.TOOLS) == base.TOOLS, "need trusted frozen compilers")
    name, build = (RESIDUAL, base.residual.BUILD) if residual else (PAYMENT, payment.BUILD)
    root = machine / name
    seen = set()
    old = matched.replay(previous, seen=seen)
    new = matched.replay(candidate, build, seen=seen)
    result = {"timing": new, "previous": old, "release": base.release(root, name)}
    if residual:
        result["goals_from"] = {"build": PAYMENT, "ofuda": base.release(machine / PAYMENT, PAYMENT)["ofuda"]}
    result["goals"] = base.goals(machine, PAYMENT if residual else "valid-first", name)
    if payment_first is not None:
        result["payment_first_comparison"] = compare_payment(payment_first, candidate)
    with TemporaryDirectory(prefix="payment-proof-") as tmp, ThreadPoolExecutor(3) as pool:
        induction = pool.submit(adaptive_induction.build, delta_archive, Path(tmp) / "proof", lean_bin)
        calling = pool.submit(caller_report, study, previous, old, candidate, new, lean_bin, name)
        replay = pool.submit(base.verify.replay, root.resolve(), tools.resolve(), Path(tmp), {})
        program = arm.linked(candidate / "chain/measure")
        report = base.adaptive_proof.verify_body(program)
        require(report["sha256"] == new["batch"] and report["frame_bytes"] == 544,
                "wrong batch binding")
        result["batch"] = report
        result["controls"] = base.adaptive_proof.controls(program)
        result["core_row"] = adaptive_core.audit(machine, root / "core-rows", mutations=True,
                                                 names=(name,))[name]
        result["lrat"] = adaptive_lrat.audit(program, root / "lrat", mutations=True)
        require(result["lrat"]["paths"] == sum(sum(row.values()) for row in report["paths"].values()),
                "different path inventory")
        result["caller"] = calling.result()
        result["replay"] = replay.result()
        result["induction"] = induction.result()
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
    parser.add_argument("--residual", action="store_true", help="verify the residual-credit build")
    parser.add_argument("--payment-first", type=Path, help="compare both links with this payment-first archive")
    parser.add_argument("--require-faster", action="store_true")
    args = vars(parser.parse_args())
    if args["payment_first"] and not args["residual"]:
        parser.error("--payment-first requires --residual")
    gate = args.pop("require_faster")
    result = audit(**args)
    print(json.dumps(result, sort_keys=True, indent=2))
    if gate and result["timing"]["wall_passes"] != result["timing"]["unique_blocks"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
