"""Verify the size and alignment checks in the exact timed String encoder."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from core_expr import Terms, boolean, num
from core_source import Core
from core_binding import replay
from flow import signed, words
from macho import Image, require

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def obligation(image, core, *, release=False):
    addr, data = image.symbol("_makoto_encode_prepared")
    code = words(data)
    t = Terms()
    align, cap, n = (t.var(k, 64) for k in ("alignment", "capacity", "length"))
    valid, admitted, bad = boolean(False), boolean(False), boolean(False)
    ids = {f["name"]["module"] + "::" + f["name"]["name"]: i for i, f in enumerate(core["fns"])}
    source = Core(core, t)
    layout = next(
        e["Enum"]["variants"]
        for e in core["types"]
        if e.get("Enum", {}).get("name") == {"name": "Layout", "module": "payload"}
    )
    start_ok, source_start = t.outcomes(
        source.run(
            ids["frame::payload_start"], {0: num(layout.index("Compact"), 32), 1: align}, boolean(True)
        ),
        64,
    )
    width_ok, source_width = t.outcomes(source.run(ids["payload::varint_width"], {0: n}, boolean(True)), 64)
    # Bind the ABI layout of the only non-stack load in this block.
    obj = next(
        e["Struct"]
        for e in core["types"]
        if e.get("Struct", {}).get("name") == {"name": "Text", "module": "text"}
    )
    require(
        [(f["name"], f["ty"]) for f in obj["fields"]]
        == [("bytes", {"Array": [{"Int": "U8"}, 65535]}), ("used", {"Int": "Usize"})],
        "changed Text layout",
    )
    # Checked, fixed 160-byte private frame; these stores are unobservable in the
    # projected entry decision and none of them are read on the inspected paths.
    frame = {
        0: 0xD10283FF,
        1: 0xA90757F6,
        2: 0xA9084FF4,
        3: 0xA9097BFD,
        4: 0x910243FD,
        5: 0xA93C07A0,
        7: 0xA90423E2,
        15: 0x79006FFF,
        18: 0xB80323FF,
        22: 0xA90193EB,
        25: 0xF90017E8,
        28: 0x3900C3E9,
        29: 0x3900C7FF,
        31: 0xF9001FE9,
        32: 0xA9007FFF,
        33: 0xF9000BFF,
    }
    # One fewer saved register pair shifts the release guard by one word.
    # The optimized release prefix writer starts inline with CMP length,#128.
    if release:
        frame = {index-1: word for index, word in frame.items() if index > 7}
        frame.update({0:0xd10203ff,1:0xa9064ff4,2:0xa9077bfd,3:0x9101c3fd,4:0xa93e07a0,6:0xa93d23a2})
        accepted, rejected, seal, width_reg = 52, 110, 112, 10
        require(code[accepted:accepted+2] == [0xf102027f,0x54000303], "changed inlined prefix entry")
    else:
        accepted, rejected, seal, width_reg = 53, 92, 94, 9
        require(code[accepted:accepted+5] == [0xA93D07A0,0xAA0003F4,0xD100C3A0,0xAA0103F5,0xAA0803E1],
                "changed prefix call setup")
    require(code[rejected:seal] == [0x52800028,0x3900C3E8], "changed failure block")
    shift = int(release)
    seen = set()
    max_steps = {accepted: 0, rejected: 0, seal: 0}
    todo = [(0, {1: cap, 4: align, 31: num(0, 64)}, None, None, boolean(True), 0, None, None, 0)]
    while todo:
        pc, r, c, z, guard, loops, width, failed, steps = todo.pop()
        if pc in (accepted, rejected, seal):
            max_steps[pc] = max(max_steps[pc], steps)
            valid = t.either(valid, guard)
            if pc == accepted:
                admitted = t.either(admitted, guard)
                eq = t.both(t.op(r[8], "==", source_start), t.op(width, "==", source_width))
                bad = t.either(bad, t.both(guard, t.no(eq)))
            elif pc == seal:
                # [sp,#0x30] holds the CSET result. The direct edge skips
                # the later writer.failed = 1 block and must already be failed.
                bad = t.either(bad, t.both(guard, t.op(failed, "!=", num(1, 64))))
            continue
        require(0 <= pc < accepted, "unknown guard exit")
        if pc == 41-shift:
            loops += 1
            if loops > 10:
                bad = t.either(bad, guard)
                continue
        seen.add(pc)
        w = code[pc]
        rd, rn, rm = w & 31, w >> 5 & 31, w >> 16 & 31

        def cc(k):
            return {
                0: lambda: z,
                2: lambda: c,
                3: lambda: t.no(c),
                8: lambda: t.both(c, t.no(z)),
                9: lambda: t.either(t.no(c), z),
            }[k]()

        branch = None
        if pc in frame:
            require(w == frame[pc], "unexpected private stack access")
            if pc == 28-shift:
                failed = r[9]
        elif pc == 36-shift:
            require(
                w == 0xF8696873 and r[rm].literal == 65536 and rn == 3 and 3 not in r,
                "length must come from the prepared Text",
            )
            r[rd] = n
        elif w & 0xFF800000 in (0x52800000, 0x92800000):
            v = (w >> 5 & 65535) << (16 * (w >> 21 & 3))
            r[rd] = num(v if w >> 31 == 0 else ~v, 64)
        elif w & 0xFFE0FFE0 == 0xAA0003E0:
            r[rd] = r[rm]
        elif w & 0xFFE0FC00 == 0xCA000000:
            r[rd] = t.op(r[rn], "^^^", r[rm])
        elif w & 0xFFC0FC00 == 0xD340FC00:
            r[rd] = t.op(r[rn], ">>>", num(w >> 16 & 63, 64))
        elif w & 0x9FC00000 == 0x91000000 or w & 0xFFE0FC00 == 0xEB000000:
            b = num(w >> 10 & 4095, 64) if w & 0x9FC00000 == 0x91000000 else r[rm]
            a = r[rn]
            if w >> 29 & 1:
                require(w >> 30 & 1, "unsupported addition flags")
                c, z = t.op(a, ">=", b), t.op(a, "==", b)
            if rd != 31:
                r[rd] = t.op(a, "-" if w >> 30 & 1 else "+", b)
        elif w == 0x1A9F17E9:
            r[9] = t.select(z, num(1, 64), num(0, 64))
        elif w & 0xFFE00C00 == 0x9A800000:
            r[rd] = t.select(cc(w >> 12 & 15), r[rn], r[rm])
        elif w & 0xFF000010 == 0x54000000:
            branch = cc(w & 15)
        elif w & 0xFE000000 == 0xB4000000:
            branch = t.op(r[rd], "!=" if w >> 24 & 1 else "==", num(0, 64))
        else:
            raise ValueError(f"unknown encoder guard instruction {w:#x} at {pc}")
        if pc == 45-shift:
            width = r[width_reg]
        if branch is not None:
            dest = pc + signed(w >> 5 & 0x7FFFF, 19)
            todo.append((dest, dict(r), c, z, t.both(guard, branch), loops, width, failed, steps+1))
            guard = t.both(guard, t.no(branch))
        todo.append((pc + 1, r, c, z, guard, loops, width, failed, steps+1))
    require(seen == set(range(accepted)), "uncovered encoder guard instruction")
    total = t.op(t.op(t.resize(source_start, 66), "+", t.resize(source_width, 66)), "+", t.resize(n, 66))
    want = t.both(
        t.both(t.op(source_start, "!=", num(0, 64)), t.op(n, "<=", num(65535, 64))),
        t.op(total, "<=", t.resize(cap, 66)),
    )
    # Show that every accepted input has a frame-path proof. These cases use
    # exactly the length and alignment boundaries in FramePath.
    aligned = t.both(
        t.op(align, "!=", num(0, 64)),
        t.op(t.op(align, "&&&", t.op(align, "-", num(1, 64))), "==", num(0, 64)),
    )

    def pick_le(term, upper, small, large):
        return t.select(t.op(term, "<=", num(upper, 64)), num(small, 64), large)

    size_start = pick_le(align, 8, 40, pick_le(align, 16, 48, pick_le(align, 32, 64, align)))
    size_width = pick_le(n, 127, 1, pick_le(n, 16383, 2, num(3, 64)))
    partition = t.both(
        aligned, t.both(t.op(source_start, "==", size_start), t.op(source_width, "==", size_width))
    )
    valid = t.both(valid, t.either(t.no(admitted), partition))
    claim = t.both(
        t.both(t.both(start_ok, width_ok), t.no(source.unfinished)),
        t.both(t.both(valid, t.no(bad)), t.op(admitted, "==", want)),
    )
    proof = t.theorem(
        "preflight",
        claim,
        "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 180})",
    )
    return proof, {"symbol": "_makoto_encode_prepared", "entry": addr, "checked_words": len(seen),
                   "max_steps_to_partition": {"success": max_steps[accepted],
                                              "short-or-oversize": max_steps[rejected],
                                              "bad-alignment": max_steps[seal]}}


def run(imagefile, corefile, out, *, release=False):
    out.mkdir(parents=True, exist_ok=True)
    image = Image(imagefile)
    proof, info = obligation(image, json.loads(corefile.read_bytes()), release=release)
    audit = (HERE / "core_axioms.lean.inc").read_text()
    path = out / "Prepared.lean"
    path.write_text(
        "import Std.Tactic.BVDecide\nimport Lean\nset_option maxRecDepth 65536\n"
        "set_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\n"
        + proof
        + audit
        + "\nrun_cmd checkCoreAxioms `preflight true\n"
    )
    cadical = subprocess.check_output(["lake", "env", "which", "cadical"], cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(out), MAKOTO_CORE_LRAT_DIR=str(out), MAKOTO_CORE_CADICAL=cadical)
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            f"-Dsat.solver={HERE / 'core_lrat.sh'}",
            "-DwarningAsError=true",
            "-R",
            str(out),
            "-o",
            str(out / "Prepared.olean"),
            str(path),
        ],
        cwd=FORMAL,
        check=True,
        env=env,
    )
    subprocess.run(["lake", "env", "leanchecker", "Prepared"], cwd=FORMAL, check=True, env=env)
    replay(out / "problem.cnf", out / "refutation.lrat")
    return dict(
        info,
        image_sha256=hashlib.sha256(image.data).hexdigest(),
        property="reaches the length write iff compact header, length prefix and text fit the output",
    )


def check_mutations(source, core, *, release=False):
    image = Image(source)
    mode = "guards-release" if release else "guards"
    metadata = {"symbols": image.instruction_symbols()}
    for control, data in image.controls(mode, metadata, checker="encoder_controls"):
        with tempfile.TemporaryDirectory(prefix="norito-guard-control-") as folder:
            out = Path(folder)
            candidate = out / "candidate"
            candidate.write_bytes(data)
            try:
                run(candidate, core, out, release=release)
            except subprocess.CalledProcessError as error:
                if error.returncode != 1 or "lean" not in error.cmd:
                    raise
                print("Rejected", control["label"], flush=True)
            else:
                raise ValueError("accepted mutation: " + control["label"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--release", action="store_true")
    for key in ("image", "core"):
        p.add_argument("--" + key, required=True, type=Path)
    action = p.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--mutations", action="store_true")
    args = p.parse_args()
    if args.mutations:
        check_mutations(args.image, args.core, release=args.release)
    else:
        print(json.dumps(run(args.image, args.core, args.output.resolve(), release=args.release)))
