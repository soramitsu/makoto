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
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

if __package__:
    from . import adaptive_verify as base, adaptive_core, adaptive_induction, adaptive_lrat, linked_verify
else:
    import adaptive_verify as base
    import adaptive_core
    import adaptive_induction
    import adaptive_lrat
    import linked_verify

caller, arm, require = base.caller, base.arm, base.require
payment = base.payment_first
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


def leading_edits(before, after, offset):
    """Compare the entire text, requiring the exact ordered pair of loads."""
    require(0 <= offset <= len(before) - 989*4 and offset % 4 == 0, "unexpected batch extent")
    start = offset + 761*4
    # LDR X11,[X23,X8,LSL #3] and LDRB W3,[X13,X8]
    count, kind = struct.pack("<I", 0xf8687aeb), struct.pack("<I", 0x386869a3)
    require(before[start:start+8] == count + kind, "unexpected original loads")
    require(after == before[:start] + kind + count + before[start+8:], "unexpected linked text edits")
    return {"batch_words": [761, 762], "changed_bytes": sum(a != b for a, b in zip(count, kind))*2}


# Word offsets in record_batch, relative to the leading build. Checking
# all __text bytes also covers the Rust loop, caller and branch targets.
FEE_LOADS = {
    762: (0xf8687aeb, 0xf8687aa1), 764: (0xf8687aa1, 0xf8687aeb),
    784: (0xf8687b01, 0xf8687b03), 785: (0xf86878a3, 0xf86878a4),
    787: (0xeb0b003f, 0xeb0b007f), 788: (0xfa440060, 0xfa410080),
    796: (0xab0c008c, 0xab0c002c), 805: (0xf8687a8b, 0xf8687aa4),
    806: (0xf8687aa4, 0xf8687a8b), 894: (0xaa0403e1, 0xaa0103e4),
}


def collected_edits(before, after, offset):
    require(0 <= offset <= len(before) - 989*4 and offset % 4 == 0, "unexpected batch extent")
    expected = bytearray(before)
    for pc, (old, new) in FEE_LOADS.items():
        start = offset + pc*4
        require(struct.unpack_from("<I", before, start) == (old,), "unexpected original instruction")
        struct.pack_into("<I", expected, start, new)
    require(after == expected, "unexpected linked text edits")
    return {"batch_words": sorted(FEE_LOADS), "changed_bytes": sum(x != y for x, y in zip(before, after))}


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
        require(rust_words(before) == rust_words(after), "Rust loop differs from payment-first")
        edits = {RESIDUAL: residual_edits, LEADING: leading_edits, COLLECTED: collected_edits}[name]
        report = edits(old, new, start - before.text.addr)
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
    linked = {"first": y.first, "adapter": y.adapter, "batch": y.batch, "panic": y.panic,
              "closure_sha256": sha256(y.closure).hexdigest(),
              "adapter_sha256": sha256(y.bridge).hexdigest(), "batch_sha256": new["batch"],
              "image_sha256": new["images"]["chain"]}
    return {"stack_bytes": 880, "controls": controls, "linked": linked,
            "lean": caller.replay(caller.lean_source(family), lean_bin)}


def bind_call(proof, name, release, row, symbolic, lrat, linked):
    """The certificate, cut interpreter and path checks must describe the same call."""
    image = proof["linked_image"]
    keys = ("image_sha256", "batch_sha256", "closure_sha256", "adapter_sha256",
            "first", "adapter", "batch", "panic")
    require({k: image[k] for k in keys} == linked and image["image_sha256"] == IMAGES[name] and
            image["batch_sha256"] == proof["batch"], "unbound caller or image")
    coverage = proof["coverage"]
    words = sum(coverage[k] for k in ("scalar", "sample", "pointer_frame_and_abi"))
    require(proof["variant"] == name and words == symbolic["instructions"] == 989 and
            proof["batch"] == symbolic["sha256"] == lrat["body"] and
            proof["ofuda"] == release["ofuda"] == row["ofuda"], "unbound call proof")


def bind_repeat(candidate, repeat, first, second):
    """Replay may use a different output path. Compare all mapped sections and call sites."""
    links = {}
    for kind in ("chain", "slices"):
        link = base.verify.compare_images(candidate / kind / "measure", repeat / kind / "measure")
        require(link["image_sha256"] == first["images"][kind] and
                link["rebuild_sha256"] == second["images"][kind] and
                link["function_sha256"] == first["batch"] == second["batch"], "unbound timing repeat")
        links[kind] = link
    return links


def faster(result):
    if "paired_timing" in result:
        study, expected = result["paired_timing"], 36
    else:
        study, expected = result["timing"], 18
    return study["wall_passes"] == study["unique_blocks"] == expected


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
            induction = pool.submit(adaptive_induction.build, delta_archive, Path(tmp) / "proof", lean_bin)
        calling = pool.submit(caller_report, study, previous, old, candidate, new, lean_bin, name)
        replay = pool.submit(base.verify.replay, root.resolve(), tools.resolve(), Path(tmp), {})
        program = arm.linked(candidate / "chain/measure")
        report = base.adaptive_proof.verify_body(program, timeout_ms=solver_timeout * 1000)
        require(report["sha256"] == new["batch"] and report["frame_bytes"] == 544,
                "wrong batch binding")
        result["batch"] = report
        result["controls"] = base.adaptive_proof.controls(program, timeout_ms=solver_timeout * 1000)
        result["core_row"] = adaptive_core.audit(machine, root / "core-rows", mutations=True,
                                                 names=(name,))[name]
        result["lrat"] = adaptive_lrat.audit(program, root / "lrat", mutations=True)
        require(result["lrat"]["paths"] == sum(sum(row.values()) for row in report["paths"].values()),
                "different path inventory")
        result["caller"] = calling.result()
        result["replay"] = replay.result()
        if direct is None:
            result["induction"] = induction.result()
        else:
            # Projection builds Z3 terms too. Keep all users of the default
            # context on the calling thread.
            result["induction"] = linked_verify.build(machine, delta_archive, candidate / "chain/measure",
                                                     direct, lean_bin, schedule=name)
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
