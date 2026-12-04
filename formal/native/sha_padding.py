"""Relate the signed Core and linked ARM64 memory effects of the SHA padding helpers."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from flow import linkage, signed, words
from macho import Image, require

FORMAL = Path(__file__).resolve().parents[1] / "lean"
ZERO = -1


def shape(fn):
    params = fn["params"]
    require(
        not fn["effects"]
        and fn["ret"] == "Unit"
        and [(p["local"], p["mode"]) for p in params]
        == [(j, "RefMut" if j == 0 else "Value") for j in range(len(params))],
        "unexpected padding ABI",
    )
    ty, n = fn["locals"][0]["ty"]["Array"]
    require(ty == {"Int": "U8"} and n in (64, 128), "expected SHA block")
    require(
        all(fn["locals"][p["local"]]["ty"] in ({"Int": "U64"}, {"Int": "Usize"}) for p in params[1:]),
        "expected word input",
    )
    return n


def core_effect(fn, init, parameters):
    """All concrete arithmetic is checked at its declared Core width. Opaque
    byte identifiers represent arbitrary independent block and length bytes."""
    a = list(init)
    reg = {i + 1: v for i, v in enumerate(parameters)}
    returned = False

    def operand(o):
        if set(o) == {"Copy"}:
            return reg[o["Copy"]]
        x = o["Const"]["Int"]
        return int(x["value"])

    def store(r, value):
        ty = fn["locals"][r]["ty"]
        if "Int" in ty:
            bits = {"U8": 8, "U32": 32, "Usize": 64, "U64": 64}[ty["Int"]]
            if isinstance(value, tuple):
                require(len(value) == bits // 8, "incorrect symbolic word width")
            else:
                require(0 <= value < 1 << bits, "Core integer overflow")
        else:
            require(ty == "Bool" and isinstance(value, bool), "expected Boolean")
        reg[r] = value

    def block(stmts):
        nonlocal returned
        for stmt in stmts:
            require(not returned, "statement after return")
            k, v = next(iter(stmt["kind"].items()))
            if k == "Let":
                t, x = next(iter(v["rv"].items()))
                if t == "Use":
                    ans = operand(x)
                elif t == "Load":
                    require(not x["proj"], "unsupported load")
                    ans = reg[x["local"]]
                elif t == "Cast":
                    ans = operand(x["arg"])
                    if isinstance(ans, tuple):
                        require(x["to"] == "U8" and x["wrapping"], "unsupported symbolic cast")
                        ans = ans[:1]
                elif t == "Binary":
                    left, right = operand(x["lhs"]), operand(x["rhs"])
                    if x["op"] == "Shr":
                        require(
                            isinstance(left, tuple) and right % 8 == 0 and 0 <= right < 8 * len(left),
                            "unsupported shift",
                        )
                        ans = left[right // 8 :] + (ZERO,) * (right // 8)
                    elif x["op"] == "Add":
                        ans = left + right
                    elif x["op"] == "Sub":
                        ans = left - right
                    elif x["op"] == "Mul":
                        ans = left * right
                    elif x["op"] == "Lt":
                        ans = left < right
                    else:
                        raise ValueError("unsupported Core operator")
                else:
                    raise ValueError("unsupported Core assignment")
                store(v["dst"], ans)
            elif k == "BoundsCheck":
                require(v["place"] == {"local": 0, "proj": []}, "wrong array")
                index = operand(v["index"])
                require(0 <= index < len(a), "Core bounds fault")
                store(v["dst"], index)
            elif k == "Assign":
                val = operand(v["src"])
                p = v["place"]
                if not p["proj"]:
                    store(p["local"], val)
                else:
                    require(
                        p["local"] == 0
                        and len(p["proj"]) == 1
                        and (val == 0 or isinstance(val, tuple) and len(val) == 1),
                        "invalid byte store",
                    )
                    ix = reg[p["proj"][0]["Index"]]
                    require(0 <= ix < len(a), "array write outside bounds")
                    a[ix] = ZERO if val == 0 else val[0]
            elif k == "While":
                for _ in range(len(a) + 1):
                    block(v["head"])
                    if not operand(v["cond"]):
                        break
                    block(v["body"])
                else:
                    raise ValueError("source loop did not exit")
            elif k == "Return":
                require(v["value"] is None, "non-unit return")
                returned = True
            else:
                raise ValueError("unsupported Core statement " + k)

    block(fn["body"])
    require(returned, "Core did not return")
    return a


def native_effect(code, base, imports, init, params):
    a = list(init)
    reg = {0: ("ptr", 0), **{j + 1: v for j, v in enumerate(params)}}
    frame, cmp = False, None
    pc = 0
    seen = set()

    def use_ptr(r):
        v = reg[r]
        require(isinstance(v, tuple) and len(v) == 2 and v[0] == "ptr", "expected block pointer")
        return v[1]

    def write(off, v):
        require(0 <= off <= off + len(v) <= len(a), "out-of-bounds native store")
        a[off : off + len(v)] = v

    while pc not in seen:
        require(0 <= pc < len(code), "native PC out of bounds")
        seen.add(pc)
        w = code[pc]
        rd, rn, rm = w & 31, w >> 5 & 31, w >> 16 & 31
        if w == 0xD65F03C0:
            require(not frame and reg[0] == 0, "wrong unit return or frame")
            return a, seen
        if w == 0xA9BF7BFD:
            require(not frame, "nested frame")
            frame = True
        elif w == 0x910003FD:
            require(frame, "frame missing")
        elif w == 0xA8C17BFD:
            require(frame, "restore without save")
            frame = False
        elif w & 0xFFC0001F == 0xF100001F:
            cmp = (reg[rn], w >> 10 & 4095)
        elif w & 0xFF00001F == 0x54000008:
            require(cmp is not None, "unknown flags")
            if cmp[0] > cmp[1]:
                pc += signed(w >> 5 & 0x7FFFF, 19)
                continue
        elif w & 0xFFE0FFE0 == 0xAA0003E0:
            reg[rd] = reg[rm]
        elif w & 0xFFE00000 == 0x52800000:
            reg[rd] = w >> 5 & 65535
        elif w & 0xFFE0FC00 == 0xCB000000:
            require(reg[rn] >= reg[rm], "unexpected wrapping subtraction")
            reg[rd] = reg[rn] - reg[rm]
        elif w & 0xFFE0FC00 == 0x8B000000:
            reg[rd] = ("ptr", use_ptr(rn) + reg[rm])
        elif w >> 26 == 0x25:
            dst = base + 4 * (pc + signed(w & 0x3FFFFFF, 26))
            require(frame and imports.get(dst) == "_bzero", "unknown call")
            count = reg[1]
            require(isinstance(count, int) and 0 <= count <= len(a), "invalid bzero count")
            write(use_ptr(0), [ZERO] * count)
            reg.clear()
        elif w & 0xFFFFFC00 == 0xDAC00C00:
            reg[rd] = tuple(reversed(reg[rn]))
        elif w & 0xFFC0FC00 == 0xD340FC00:
            shift = w >> 16 & 63
            require(shift % 8 == 0, "non-byte shift")
            reg[rd] = reg[rn][shift // 8 :] + (ZERO,) * (shift // 8)
        elif w & 0xFFC00000 in (0x39000000, 0xF9000000):
            width = 8 if w >> 30 == 3 else 1
            val = reg[rd]
            require(isinstance(val, tuple) and len(val) == 8, "expected symbolic input word")
            write(use_ptr(rn) + (w >> 10 & 4095) * width, val[:width])
        else:
            raise ValueError(f"unhandled padding word {w:#x}")
        pc += 1
    raise ValueError("native loop requires additional invariants")


def run(image, core, out):
    names = {m + "::" + fn for m in ("sha2", "sha512") for fn in ("clear_tail", "write_length")}
    imports, _ = linkage(image)
    entries = image.core_entries(core)
    results = []
    module = [
        "import Std",
        "set_option maxRecDepth 32768",
        "/-- Byte labels denote independent values from the original memory or length words. -/",
        "def applyMap (m : List Int) (value : Int → UInt8) := m.map value",
    ]
    for j, fn in enumerate(core["fns"]):
        name = fn["name"]["module"] + "::" + fn["name"]["name"]
        if name not in names:
            continue
        size = shape(fn)
        ptr, raw = entries[j]
        code = words(raw)
        initial = list(range(size))
        covered = set()

        def effects(args):
            src = core_effect(fn, initial, args)
            native, seen = native_effect(code, ptr, imports, initial, args)
            covered.update(seen)
            require(src == native, "Core and native byte effects differ in " + name)
            return src, native

        if name.endswith("clear_tail"):
            cuts = [[], []]
            for start in range(size + 1):
                for outcuts, m in zip(cuts, effects([start])):
                    cut = m.index(ZERO) if ZERO in m else size
                    require(m == initial[:cut] + [ZERO] * (size - cut), "invalid tail-clearing effect")
                    outcuts.append(cut)
            # A finite witness for every valid start and universally quantified memory.
            literal = lambda xs: "[" + ",".join(map(str, xs)) + "]"
            a, b = [literal(c) for c in cuts]
            module.append(
                f"theorem clear{j} (start : Fin {size + 1}) (i : Nat) (old : Nat → UInt8) :\n"
                f" (if i < ({a} : List Nat)[start.val]! ∨ {size} ≤ i then old i else 0) =\n"
                f" (if i < ({b} : List Nat)[start.val]! ∨ {size} ≤ i then old i else 0) := rfl"
            )
        else:
            args = [tuple(range(size + 8 * k, size + 8 * k + 8)) for k in range(len(fn["params"]) - 1)]
            a, b = effects(args)
            module.append(
                f"theorem length{j} (value : Int → UInt8) : applyMap {a} value = applyMap {b} value := rfl"
            )
        require(covered == set(range(len(code))), "unaccounted SHA padding instruction")
        results.append(
            {
                "id": j,
                "name": name,
                "reachable_words": len(covered),
                "domain": "valid block; start ≤ block size for clear_tail",
                "effect": "all bytes of the native and Core result agree",
            }
        )
    require(len(results) == len(names), "missing padding helper")
    out.mkdir(exist_ok=True, parents=True)
    src = out / "ShaPadding.lean"
    src.write_text("\n".join(module) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", str(out), "-o", str(out / "ShaPadding.olean"), str(src)],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ShaPadding"], cwd=FORMAL, env=env, check=True)
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    print(json.dumps(run(Image(a.image), json.loads(a.core.read_bytes()), a.out.resolve())))
