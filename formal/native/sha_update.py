"""Check SHA-2 streaming updates, including the byte loop, counters and full object writeback."""

import argparse
from core_binding import binding_digest
import json
import os
from pathlib import Path
import subprocess
import struct

from flow import linkage, signed
from macho import Image, require
from utf8 import Routine
from text_object import call

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def byte_loop(r, at, compress, size, prefix=False):
    """The header CBZ skips the loop for zero; each nonempty iteration consumes
    exactly one byte. The registered relative branches bind the Lean induction
    to this head and exit, including the reset after the compression call."""
    mask = {64: 0x924016C8, 128: 0x92401AC8}[size]
    if prefix:
        mask = 0x92401AA8  # AND X8,X21,#127
    guard = r.get(at)
    require(guard in ((0xB4000242,) if prefix else (0xB4000234, 0xB4000254)), "expected CBZ X20 at the byte-loop entry")
    masked = prefix or guard == 0xB4000254
    # Release lowering masks the bounded cursor before the store. ShaUpdate.masked_loop
    # proves that operation preserves the Core transition for all iterations.
    store = (
        [{64: 0x92401509, 128: 0x92401909}[size], (0x384016CA if prefix else 0x384016AA), 0x38296AEA]
        if masked else [0x384016A9, 0x38286AE9]
    )
    r.fixed(
        at + 4,
        [
            mask,
            0x910003F7 | ((size // 2) << 10),
            0xAA1403F8,
            0x14000003,
            0xF1000718,
            (0x54000180 if masked else 0x54000160),
            *store,
            0x91000508,
            0xF100011F | (size << 10),
            (0x54FFFF21 if masked else 0x54FFFF41),
            0x910003E0,
            0x910003E1 | ((size // 2) << 10),
        ],
    )
    bl = at + (60 if masked else 56)
    require(call(r, bl) == compress, "wrong block compressor")
    r.fixed(bl + 4, [0xD2800008, 0x17FFFFF4 if masked else 0x17FFFFF5])
    return bl + 12


def execute(img, r, core_callee, width, carry, empty, *, prefix_fits=None):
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
    length = "descriptor length"
    prefix = prefix_fits is not None
    count = "supplied prefix length" if prefix else length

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
        require(k != "ctx" or prefix_fits is not False, "rejected prefix accessed context")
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
    compared = None
    if prefix:
        reg[2] = count
    checked_extent = False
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
                sp == 0 and reg[0] == int(prefix_fits is True) and all(reg[k] == v for k, v in saved.items()), "update return ABI"
            )
            break
        if w in (0xB4000234, 0xB4000254, 0xB4000242):
            require(
                not post
                and reg[19] == ("ctx", 0)
                and reg[20] == count and (not prefix or checked_extent and reg[2] == count)
                and reg[22 if prefix else 21] == data
                and reg[21 if prefix else 22] == initial[lowoff : lowoff + 8],
                "unproved loop entry",
            )
            require(
                [stack[i] for i in range(sp, sp + 3 * width // 2)] == initial[offset:lowoff],
                "wrong initial block/state",
            )
            pc = byte_loop(r, pc, core_callee, width, prefix)
            for j, b in enumerate(after):
                stack[sp + j] = b
            if not empty:
                # The loop advances X21 and changes X23/X24. BL may destroy
                # the link register, caller GPRs and all live vector registers
                # in this routine (V0/V1). Retain only loop-invariant inputs.
                for j in (*range(19), 22 if prefix else 21, 23, 24, 30, *range(32, 64)):
                    reg.pop(j, None)
            post = True
            continue
        if prefix and w == 0x54000069:  # B.LS to the accepted prefix
            require(compared == (count, length) and not checked_extent, "wrong prefix extent comparison")
            checked_extent = True
            if prefix_fits:
                pc += 4 * signed(w >> 5 & 0x7FFFF, 19)
                continue
        elif prefix and w >> 26 == 5:
            pc += 4 * signed(w & 0x3FFFFFF, 26)
            continue
        elif w == 0x91000529:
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
        elif w in (0x8B1402C8, 0xAB1402C8, 0xAB1402A8):
            require(
                reg[n] == initial[lowoff : lowoff + 8] and reg[m] == count,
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
            compared = reg[n], reg[m]
            equal = compared[0] == compared[1]
        elif w & 0xFF00001F == 0x54000001:
            require(equal, "canary changed")
        elif w in (0x52800000, 0x52800020):
            reg[0] = (w >> 5) & 1
        else:
            raise ValueError(f"unsupported update word {w:#x}")
        pc += 4
    else:
        raise ValueError("unexpected outer loop")
    if prefix:
        require(checked_extent, "prefix extent unchecked")
    if prefix_fits is False:
        require(ctx == initial and not post, "rejected prefix mutated state or consumed bytes")
        return seen
    expected = initial.copy()
    expected[offset:lowoff] = after
    expected[lowoff : lowoff + 8] = box("sum", 8)
    if width == 128 and carry:
        expected[lowoff + 8 :] = box("high+1", 8)
    require(ctx == expected and post, "machine output differs from Core update")
    return seen


def prefix_mutations(image, entry, compressor):
    base, body = entry
    changes = [(0x54000069, 0x54000063),    # B.LS -> B.LO, excluding equality
               (0x384016ca, 0x384016aa),    # load through the saved low limb
               (0x52800020, 0x52800000)]    # report failure after updating
    for original, replacement in changes:
        altered = list(struct.unpack(f"<{len(body)//4}I", body))
        at, = [i for i, w in enumerate(altered) if w == original]
        altered[at] = replacement
        candidate = Routine(base, struct.pack(f"<{len(altered)}I", *altered))
        try:
            execute(image, candidate, compressor, 128, False, False, prefix_fits=True)
        except ValueError:
            continue
        raise ValueError(f"SHA-512 prefix mutation survived at byte {4*at}")
    return len(changes)


def run(img, core, out):
    selected = [(i, f) for i, f in enumerate(core["fns"])
                if f["name"]["module"] in ("sha2", "sha512") and f["name"]["name"] in ("update", "update_prefix")]
    with_prefix = any(fn["name"]["name"] == "update_prefix" for _, fn in selected)
    digest = ("fe5503c7a7389d92a83d178ee852fb4f1eb308ee3cfb4d20d7141ccf2b4b9444" if with_prefix else
              "d704630104afc493f5d2329fea35898169873e7774e7c282f3c0b1271d055056")
    require(binding_digest(core, [f for _, f in selected], source_locations=False) == digest,
            "review Core update transitions")
    entries = img.core_entries(core)
    out.mkdir(exist_ok=True, parents=True)
    result = []
    for i, f in selected:
        mod = f["name"]["module"]
        width = 64 if mod == "sha2" else 128
        j = next(i for i, g in enumerate(core["fns"]) if g["name"] == {"module": mod, "name": "compress"})
        r = Routine(*entries[i])
        prefix = f["name"]["name"] == "update_prefix"
        for empty, carry in ((True, False), (False, False), (False, True)):
            execute(img, r, entries[j][0], width, carry, empty, prefix_fits=True if prefix else None)
        if prefix:
            execute(img, r, entries[j][0], width, False, True, prefix_fits=False)
            prefix_mutations(img, entries[i], entries[j][0])
        require(len(r.seen) + 1 == len(r.words), "missing update words")
        imp, _ = linkage(img)
        require(
            imp.get(call(r, len(r.words) * 4 - 4)) == "___stack_chk_fail", "unexpected guard failure target"
        )
        result.append(
            {
                "name": mod + "::" + f["name"]["name"],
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
