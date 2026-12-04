"""Check SHA-2 streaming updates, including the byte loop, counters and full object writeback."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from flow import linkage, signed
from macho import Image, require
from utf8 import Routine
from text_object import call

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def byte_loop(r, at, compress, size):
    """The header CBZ skips the loop for zero; each nonempty iteration consumes
    exactly one byte. The registered relative branches bind the Lean induction
    to this head and exit, including the reset after the compression call."""
    mask = {64: 0x924016C8, 128: 0x92401AC8}[size]
    require(r.get(at) == 0xB4000234, "expected CBZ X20 at the byte-loop entry")
    r.fixed(
        at + 4,
        [
            mask,
            0x910003F7 | ((size // 2) << 10),
            0xAA1403F8,
            0x14000003,
            0xF1000718,
            0x54000160,
            0x384016A9,
            0x38286AE9,
            0x91000508,
            0xF100011F | (size << 10),
            0x54FFFF41,
            0x910003E0,
            0x910003E1 | ((size // 2) << 10),
        ],
    )
    require(call(r, at + 56) == compress, "wrong block compressor")
    r.fixed(at + 60, [0xD2800008, 0x17FFFFF5])
    return at + 68


def execute(img, r, core_callee, width, carry, empty):
    # Byte labels describe every observable object byte and every live stack
    # byte. References are segregated by Darwin/loan provenance.
    sp = 0
    offset = 0 if width == 64 else 8
    lowoff = offset + 3 * width // 2
    objsize = lowoff + (8 if width == 64 else 16)
    initial = [("ctx", i) for i in range(objsize)]
    after = [("digest", i) for i in range(3 * width // 2)] if not empty else initial[offset:lowoff]
    ctx = list(initial)
    stack = {}
    data = "input pointer"
    length = "length"

    def box(v, n):
        if isinstance(v, list):
            require(len(v) == n, "wrong vector width")
            return v
        if isinstance(v, int):
            return list(v.to_bytes(n, "little"))
        return [(v, i) for i in range(n)]

    def unbox(bs):
        if all(isinstance(b, int) for b in bs):
            return int.from_bytes(bytes(bs), "little")
        if isinstance(bs[0], tuple) and all(b == (bs[0][0], j) for j, b in enumerate(bs)):
            return bs[0][0]
        return bs

    def plus(p, delta):
        return (p[0], p[1] + delta) if isinstance(p, tuple) else p + delta

    def io(p, n, v=None):
        if isinstance(p, int):
            require(
                v is None and n == 8 and img.bind_names.get(p) == ("___stack_chk_guard", 1, 0),
                "unexpected GOT",
            )
            return ("canary", 0)
        k, pos = p
        if k == "canary":
            require(v is None and n == 8 and pos == 0, "invalid canary access")
            return "canary"
        if k == "desc":
            require(v is None and n == 8 and pos in (0, 8), "unexpected slice descriptor access")
            return data if pos == 0 else length
        cells = stack if k == "stack" else ctx
        require(
            (sp <= pos and pos + n <= 0)
            if k == "stack"
            else (k == "ctx" and 0 <= pos and pos + n <= objsize),
            "memory access outside valid regions",
        )
        if v is not None:
            for j, x in enumerate(box(v, n)):
                cells[pos + j] = x
        else:
            raw = [cells[pos + j] for j in range(n)]
            return raw if n == 16 else unbox(raw)

    saved = {i: f"caller{i}" for i in range(19, 31)}
    reg = {**saved, 0: ("ctx", 0), 1: ("desc", 0), 31: 0}
    pc = 0
    post = False
    seen = set()
    while pc not in seen:
        seen.add(pc)
        w = r.get(pc)
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        base = ("stack", sp) if n == 31 else reg.get(n)
        if w == 0xD65F03C0:
            require(
                sp == 0 and reg[0] == 0 and all(reg[k] == v for k, v in saved.items()), "update return ABI"
            )
            break
        if w == 0xB4000234:
            require(
                not post
                and reg[19] == ("ctx", 0)
                and reg[20] == length
                and reg[21] == data
                and reg[22] == initial[lowoff : lowoff + 8],
                "unproved loop entry",
            )
            require(
                [stack[i] for i in range(sp, sp + 3 * width // 2)] == initial[offset:lowoff],
                "wrong initial block/state",
            )
            pc = byte_loop(r, pc, core_callee, width)
            for j, b in enumerate(after):
                stack[sp + j] = b
            # X19, X20 and X22 are preserved on both paths, including BL.
            for j in list(reg):
                if j < 19:
                    reg.pop(j)
            reg[31] = 0
            post = True
            continue
        if w == 0x91000529:
            require(width == 128 and reg[n] == initial[lowoff + 8 : lowoff + 16], "wrong high counter")
            reg[d] = "high+1"
        elif w & 0xFFC00000 in (0x91000000, 0xD1000000):
            value = plus(base, (-1 if w >> 30 & 1 else 1) * (w >> 10 & 4095))
            if d == 31:
                require(value[0] == "stack" and value[1] <= 0 and value[1] % 16 == 0, "invalid SP")
                sp = value[1]
            else:
                reg[d] = value
        elif w & 0xFFE0FFE0 == 0xAA0003E0:
            reg[d] = reg[m]
        elif w & 0xFFC00000 in (0xA9000000, 0xA9400000, 0xAD000000, 0xAD400000):
            vector = w >> 26 & 1
            sz = 16 if vector else 8
            rt2 = w >> 10 & 31
            delta = sz * signed(w >> 15 & 127, 7)
            for j, y in enumerate((d, rt2)):
                p = plus(base, delta + j * sz)
                y += 32 if vector else 0
                if w >> 22 & 1:
                    reg[y] = io(p, sz)
                else:
                    io(p, sz, reg[y])
        elif w & 0x9F000000 == 0x90000000:
            reg[d] = ((r.base + pc) & ~4095) + 4096 * signed((w >> 5 & 0x7FFFF) << 2 | (w >> 29 & 3), 21)
        elif w & 0xFFC00000 in (0xF9000000, 0xF9400000):
            p = plus(base, 8 * (w >> 10 & 4095))
            if w >> 22 & 1:
                reg[d] = io(p, 8)
            else:
                io(p, 8, reg[d])
        elif w & 0xFFE00C00 in (0x3C800000, 0x3CC00000, 0xF8000000, 0xF8400000):
            vec = w >> 26 & 1
            sz = 16 if vec else 8
            rr = d + 32 if vec else d
            p = plus(base, signed(w >> 12 & 511, 9))
            if w >> 22 & 1:
                reg[rr] = io(p, sz)
            else:
                io(p, sz, reg[rr])
        elif w in (0x8B1402C8, 0xAB1402C8):
            require(
                reg[n] == initial[lowoff : lowoff + 8] and reg[m] == length,
                "wrong length increment arguments",
            )
            reg[d] = "sum"
            flags = carry if w >> 29 & 1 else None
        elif w == 0x54000083:
            if not flags:
                pc += 4 * signed(w >> 5 & 0x7FFFF, 19)
                continue
        elif w & 0xFFC00000 == 0x91000000:
            raise ValueError("unhandled immediate addition")
        elif w & 0xFFE0FC1F == 0xEB00001F:
            equal = reg[n] == reg[m]
        elif w & 0xFF00001F == 0x54000001:
            require(equal, "canary changed")
        elif w == 0x52800000:
            reg[0] = 0
        else:
            raise ValueError(f"unsupported update word {w:#x}")
        pc += 4
    else:
        raise ValueError("unexpected outer loop")
    expected = initial.copy()
    expected[offset:lowoff] = after
    expected[lowoff : lowoff + 8] = box("sum", 8)
    if width == 128 and carry:
        expected[lowoff + 8 :] = box("high+1", 8)
    require(ctx == expected and post, "machine output differs from Core update")
    return seen


def run(img, core, out):
    selected = [
        (i, f)
        for i, f in enumerate(core["fns"])
        if f["name"]["module"] in ("sha2", "sha512") and f["name"]["name"] == "update"
    ]
    require(
        hashlib.sha256(
            json.dumps([f for _, f in selected], sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()
        == "ea82cf6a38285f40790426ace0ce847fd826c5d07cd55028cb5df80394850feb",
        "review Core update transitions",
    )
    entries = img.core_entries(core)
    out.mkdir(exist_ok=True, parents=True)
    result = []
    for i, f in selected:
        mod = f["name"]["module"]
        width = 64 if mod == "sha2" else 128
        j = next(i for i, g in enumerate(core["fns"]) if g["name"] == {"module": mod, "name": "compress"})
        r = Routine(*entries[i])
        for empty, carry in ((True, False), (False, False), (False, True)):
            execute(img, r, entries[j][0], width, carry, empty)
        require(len(r.seen) + 1 == len(r.words), "missing update words")
        imp, _ = linkage(img)
        require(
            imp.get(call(r, len(r.words) * 4 - 4)) == "___stack_chk_fail", "unexpected guard failure target"
        )
        result.append(
            {
                "name": mod + "::update",
                "reachable_words": len(r.seen) - 1,
                "requires_entries": [mod + "::compress"],
                "domain": "arbitrary valid context, read-only slice and private stack, stable Darwin canary",
            }
        )
    src = HERE / "ShaUpdate.lean"
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", HERE, "-o", out / "ShaUpdate.olean", src],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ShaUpdate"], cwd=FORMAL, env=env, check=True)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    print(json.dumps(run(Image(a.image), json.loads(a.core.read_bytes()), a.out.resolve())))
