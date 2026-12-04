"""Relate every linked SHA-2 constructor result byte to the signed Core initializer."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from flow import signed, words
from macho import Image, require

FORMAL = Path(__file__).resolve().parents[1] / "lean"


def initial(core, fn, tag):
    reg = {0: tag} if tag is not None else {}

    def operand(node):
        if "Const" in node:
            c = node["Const"]["Int"]
            return int(c["value"])
        return reg[next(node[k] for k in ("Copy", "Move") if k in node)]

    def ev(stmts):
        for item in stmts:
            k, v = next(iter(item["kind"].items()))
            if k == "Switch":
                n = operand(v["scrutinee"])
                (arm,) = [a for a in v["arms"] if a["pattern"] == {"Variant": n}]
                ev(arm["body"])
            elif k == "Return":
                return operand(v["value"])
            elif k == "Let":
                op, x = next(iter(v["rv"].items()))
                if op == "Array":
                    value = list(map(operand, x))
                elif op == "Repeat":
                    value = [operand(x["elem"])] * x["len"]
                elif op == "Use":
                    value = operand(x)
                elif op == "Struct":
                    require(fn["ret"] == {"Struct": x["ty"]}, "wrong return type")
                    value = list(map(operand, x["fields"]))
                else:
                    raise ValueError("unhandled constructor rvalue " + op)
                reg[v["dst"]] = value
            else:
                raise ValueError("unhandled constructor statement " + k)

    result = ev(fn["body"])
    # The Darwin C aggregate ABI aligns each field and rounds up the structure.
    data = bytearray()

    def field(ty, v):
        if "Array" in ty:
            subtype, n = ty["Array"]
            require(len(v) == n, "wrong array width")
            return b"".join(field(subtype, x) for x in v)
        n = 4 if "Enum" in ty else {"U8": 1, "U32": 4, "U64": 8}[ty["Int"]]
        return v.to_bytes(n, "little")

    struct = core["types"][fn["ret"]["Struct"]]["Struct"]
    for f, v in zip(struct["fields"], result, strict=True):
        ty = f["ty"]
        cell = ty["Array"][0] if "Array" in ty else ty
        align = 4 if "Enum" in cell else {"U8": 1, "U32": 4, "U64": 8}[cell["Int"]]
        data.extend(bytes(-len(data) % align))
        data.extend(field(ty, v))
    return data


def execute(image, pc0, code, n, tag):
    # Registers may contain concrete bytes, immutable addresses, the opaque
    # canary or stack/return pointers. Only base+constant addressing is allowed.
    FP, LR, guard = "frame", "link", "guard"
    r = {0: 0 if tag is None else tag, 8: ("out", 0), 29: FP, 30: LR, 31: 0}
    sp = 0
    private = {}
    mem = [None] * n
    seen = set()
    pc = 0

    def add(base, k):
        return (base[0], base[1] + k) if isinstance(base, tuple) else base + k

    def io(base, size, value=None):
        if isinstance(base, int):
            if base in image.bind_names:
                require(
                    image.bind_names[base] == ("___stack_chk_guard", 1, 0) and value is None and size == 8,
                    "unrecognized loader binding",
                )
                return ("canary", 0)
            require(value is None, "write to immutable image")
            return int.from_bytes(image.read(base, size), "little")
        kind, off = base
        if kind == "canary":
            require(size == 8 and value is None and off == 0, "unexpected stack-guard access")
            return guard
        require(kind in ("stack", "out"), "bad memory region")
        cells = private if kind == "stack" else mem
        require(
            (sp <= off and off + size <= 0) if kind == "stack" else (0 <= off and off + size <= n),
            "out-of-bounds access",
        )
        if value is not None:
            bs = (
                value.to_bytes(size, "little")
                if isinstance(value, int)
                else [(value, i) for i in range(size)]
            )
            for i, b in enumerate(bs):
                cells[off + i] = b
        else:
            bs = [cells[off + i] for i in range(size)]
            if all(isinstance(b, int) for b in bs):
                return int.from_bytes(bytes(bs), "little")
            require(all(b == (bs[0][0], i) for i, b in enumerate(bs)), "mixed symbolic load")
            return bs[0][0]

    while pc not in seen:
        require(0 <= pc < len(code), "bad constructor branch")
        seen.add(pc)
        w = code[pc]
        d, rt2, rn = w & 31, w >> 10 & 31, w >> 5 & 31

        def base():
            return ("stack", sp) if rn == 31 else r[rn]

        if w == 0xD65F03C0:
            require(sp == 0 and r[29] == FP and r[30] == LR, "return ABI changed")
            break
        if w & 0xFFC00000 in (0x91000000, 0xD1000000):
            delta = (w >> 10 & 4095) * (-1 if w >> 30 & 1 else 1)
            a = add(base(), delta)
            if d == 31:
                require(a[0] == "stack" and a[1] <= 0 and a[1] % 16 == 0, "invalid SP")
                sp = a[1]
            else:
                r[d] = a
        elif w & 0x9F000000 == 0x90000000:
            r[d] = ((pc0 + 4 * pc) & ~4095) + 4096 * signed((w >> 5 & 0x7FFFF) << 2 | (w >> 29 & 3), 21)
        elif w & 0xFFC00000 in (0xA9000000, 0xA9400000, 0x29000000, 0xAD000000, 0xAD400000):
            vec = bool(w >> 26 & 1)
            size = 16 if vec else 8 if w >> 31 else 4
            addr = add(base(), size * signed(w >> 15 & 127, 7))
            for i, rt in enumerate([d, rt2]):
                dest = rt + 32 if vec else rt
                p = add(addr, i * size)
                if w >> 22 & 1:
                    r[dest] = io(p, size)
                else:
                    io(p, size, r[dest])
        elif w & 0xFFC00000 in (0xF9000000, 0xF9400000):
            p = add(base(), 8 * (w >> 10 & 4095))
            if w >> 22 & 1:
                r[d] = io(p, 8)
            else:
                io(p, 8, r[d])
        elif w & 0xFFE00C00 in (0xF8000000, 0xF8400000, 0x3C800000):
            p = add(base(), signed(w >> 12 & 511, 9))
            if w >> 22 & 1:
                r[d] = io(p, 8)
            else:
                io(p, 16 if w >> 26 & 1 else 8, r[d + (32 if w >> 26 & 1 else 0)])
        elif w == 0x6F00E400:
            r[32] = 0
        elif w & 0xFFC0001F == 0x7100001F:
            zero = (r[rn] & 0xFFFFFFFF) == (w >> 10 & 4095)
        elif w & 0xFFE0FC1F == 0xEB00001F:
            zero = r[rn] == r[w >> 16 & 31]
        elif w & 0xFF000010 == 0x54000000:
            require(w & 15 in (0, 1), "unsupported condition")
            if zero != bool(w & 1):
                pc += signed(w >> 5 & 0x7FFFF, 19)
                continue
        elif w & 0xFF000000 == 0x35000000:
            if r[d] & 0xFFFFFFFF:
                pc += signed(w >> 5 & 0x7FFFF, 19)
                continue
        elif w >> 26 == 5:
            pc += signed(w & 0x3FFFFFF, 26)
            continue
        else:
            raise ValueError(f"unhandled SHA constructor instruction {w:#x}")
        pc += 1
    else:
        raise ValueError("absent return")
    require(all(isinstance(b, int) for b in mem), "uninitialized result bytes")
    return bytes(mem), seen


def run(img, core, out):
    entries = img.core_entries(core)
    rows = []
    module = ["import Std", "set_option maxRecDepth 4000"]
    for i, (pc, raw) in entries.items():
        fn = core["fns"][i]
        mod = fn["name"]["module"]
        if fn["name"]["name"] != "new" or mod not in ("sha2", "sha512"):
            continue
        require(not fn["requires"] and not fn["effects"], "constructor preconditions changed")
        tags = [None]
        if fn["params"]:
            require(fn["params"] == [{"local": 0, "mode": "Value"}], "unexpected argument")
            tags = range(len(core["types"][fn["locals"][0]["ty"]["Enum"]]["Enum"]["variants"]))
        seen = set()
        src = []
        native = []
        for tag in tags:
            spec = initial(core, fn, tag)
            actual, path = execute(img, pc, words(raw), len(spec), tag)
            seen.update(path)
            src.append(list(spec))
            native.append(list(actual))
        module.append(f"theorem initial{i} : ({src} : List (List UInt8)) = {native} := rfl")
        require(len(seen) + 1 == len(raw) // 4, "unaccounted block in constructor")
        rows.append(
            {
                "name": mod + "::new",
                "reachable_words": len(seen),
                "domain": "each valid enum tag, disjoint indirect result slot and private stack, stable Darwin canary",
            }
        )
    require(
        len(rows) == 2 and img.dylibs[0] == "/usr/lib/libSystem.B.dylib",
        "missing constructor or invalid import",
    )
    out.mkdir(parents=True, exist_ok=True)
    src = out / "ShaInitial.lean"
    src.write_text("\n".join(module) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", out, "-o", src.with_suffix(".olean"), src],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ShaInitial"], cwd=FORMAL, env=env, check=True)
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    print(json.dumps(run(Image(a.image), json.loads(a.core.read_bytes()), a.out.resolve())))
