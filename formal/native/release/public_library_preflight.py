"""Relate the linked public-library preflight and its two refusal exits to Makoto Core."""

import hashlib
import json
import os
from pathlib import Path
import subprocess

from core_expr import Terms, boolean, num
from core_source import Core
from core_binding import replay
from flow import signed, words
from macho import Image, require

HERE = Path(__file__).resolve().parents[1]
FORMAL = HERE.parent / "lean"


def obligation(image, core, symbol):
    addr, data = image.symbol(symbol)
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
    # Bind the prepared Text layout and compact layout selector in the checked Core.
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
    # The only writes in the preflight are saves of all modified callee-saved
    # registers on the private stack. Both failure targets restore the ABI and
    # return zero without touching the caller's memory.
    frame = {
        4:0xa9ba6ffc,5:0xa90167fa,6:0xa9025ff8,7:0xa90357f6,8:0xa9044ff4,
        9:0xa9057bfd,10:0x910143fd,
    }
    accepted,rejected,seal=41,157,68
    require(code[accepted]==0xf9400014,"changed output pointer load after preflight")
    require(code[68:70]==[0xd2800000,0xd65f03c0],"unexpected early alignment refusal")
    require(code[157:165]==[0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0xa94167fa,
                          0xa8c66ffc,0xaa0803e0,0xd65f03c0],"unexpected zero-return epilogue")
    seen = set()
    max_steps = {accepted: 0, rejected: 0, seal: 0}
    todo = [(0, {3: align, 31: num(0, 64)}, None, None, boolean(True), 0, None, 0)]
    while todo:
        pc, r, c, z, guard, loops, width, steps = todo.pop()
        if pc in (accepted, rejected, seal):
            max_steps[pc] = max(max_steps[pc], steps)
            valid = t.either(valid, guard)
            if pc == accepted:
                admitted = t.either(admitted, guard)
                eq = t.both(t.op(r[9], "==", source_start), t.op(width, "==", source_width))
                bad = t.either(bad, t.both(guard, t.no(eq)))
            elif pc == rejected:
                # All refusal paths through the restore epilogue return x8.
                bad = t.either(bad, t.both(guard, t.op(r[8], "!=", num(0,64))))
            continue
        require(0 <= pc < accepted, "unknown guard exit")
        if pc == 26:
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
        elif pc == 21:
            require(
                w == 0xf8686855 and r[rm].literal == 65536 and rn == 2 and 2 not in r,
                "length must come from the prepared Text",
            )
            r[rd] = n
        elif pc == 33:
            require(w == 0xf9400413, "capacity must be loaded from the second word of the public output descriptor")
            r[rd] = cap
        elif w & 0xFF800000 in (0x52800000, 0x92800000, 0xd2800000):
            v = (w >> 5 & 65535) << (16 * (w >> 21 & 3))
            r[rd] = num(~v if w & 0xff800000 == 0x92800000 else v, 64)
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
        elif w & 0xFFE00C00 == 0x9A800000:
            r[rd] = t.select(cc(w >> 12 & 15), r[rn], r[rm])
        elif w & 0xFF000010 == 0x54000000:
            branch = cc(w & 15)
        elif w & 0xFE000000 == 0xB4000000:
            branch = t.op(r[rd], "!=" if w >> 24 & 1 else "==", num(0, 64))
        else:
            raise ValueError(f"unknown encoder guard instruction {w:#x} at {pc}")
        if pc == 30:
            width = r[11]
        if branch is not None:
            dest = pc + signed(w >> 5 & 0x7FFFF, 19)
            todo.append((dest, dict(r), c, z, t.both(guard, branch), loops, width, steps+1))
            guard = t.both(guard, t.no(branch))
        todo.append((pc + 1, r, c, z, guard, loops, width, steps+1))
    require(seen == set(range(accepted)), "uncovered encoder guard instruction")
    total = t.op(t.op(t.resize(source_start, 66), "+", t.resize(source_width, 66)), "+", t.resize(n, 66))
    want = t.both(
        t.both(t.op(source_start, "!=", num(0, 64)), t.op(n, "<=", num(65535, 64))),
        t.op(total, "<=", t.resize(cap, 66)),
    )
    # The accepted domain is partitioned by the compact prefix width and the
    # 1..8, 16, 32 and >=64 power-of-two alignments used by the frame checker.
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
    require(image.export_address(symbol) == addr, "export trie and native entry disagree")
    return proof, {"symbol": symbol, "entry": addr, "checked_words": len(seen),
                   "max_steps_to_partition": {"success": max_steps[accepted],
                                              "short-or-oversize": max_steps[rejected],
                                              "bad-alignment": max_steps[seal]}}


def run(imagefile, corefile, out, symbol):
    out.mkdir(parents=True, exist_ok=True)
    image = Image(imagefile)
    proof, info = obligation(image, json.loads(corefile.read_bytes()), symbol)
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
