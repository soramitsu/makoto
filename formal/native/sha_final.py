"""Relate the actual SHA finalizers, including the vector digest permutation, to Core."""

import argparse
from core_binding import binding_digest
import json
import os
from pathlib import Path
import subprocess

from macho import Image, linkage, require
from sha_bytes import Machine, OtherLength, Ptr, bits, pack, plus, scalar, shift

FORMAL = Path(__file__).resolve().parents[1] / "lean"
MASK = (1 << 64) - 1


def symbolic(name, n):
    return [tuple((name, 8 * i + j) for j in range(8)) for i in range(n)]


def bytes_le(word, n):
    v = bits(word, 8 * n)
    return [pack(v[i : i + 8]) for i in range(0, 8 * n, 8)]


def lanes(x, n):
    v = bits(x, 128)
    return [pack(v[i : i + n]) for i in range(0, 128, n)]


def vector(xs, n):
    return pack(tuple(b for x in xs for b in bits(x, n)))


class Final(Machine):
    def special(self, w, pc, r):
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        if w & 0xFFFFFC00 == 0x4E080C00:
            r[32 + d] = vector([r[n]] * 2, 64)
        elif w & 0xFFFFFC00 in (0x4D40CC00, 0x4DDFCC00):
            val = self.io(r[n], 8)
            r[32 + d] = vector([val] * 2, 64)
            if w & 0xFFFFFC00 == 0x4DDFCC00:
                r[n] = plus(r[n], 8)
        elif w & 0xFFFFFC00 == 0x4F435400:
            r[32 + d] = vector([shift(x, 3, 64, True) for x in lanes(r[n + 32], 64)], 64)
        elif w & 0xFFE0FC00 == 0x4E601C00:
            r[32 + d] = scalar(r[32 + n]) & ~scalar(r[32 + m])
        elif w & 0xFFFFFC00 == 0x6EE0B800:
            r[32 + d] = vector([(-scalar(x)) & MASK for x in lanes(r[32 + n], 64)], 64)
        elif w & 0xFFE0FC00 == 0x6EE04400:

            def apply(x, k):
                count = scalar(k) & 255
                count = count if count < 128 else count - 256
                return shift(x, abs(count), 64, count >= 0)

            r[32 + d] = vector([apply(x, k) for x, k in zip(lanes(r[32 + n], 64), lanes(r[32 + m], 64))], 64)
        elif w & 0xFFE0FC00 == 0x4E006000:
            table = sum((lanes(r[32 + (n + j) % 32], 8) for j in range(4)), [])
            r[32 + d] = vector([table[i] if i < len(table) else 0 for i in lanes(r[32 + m], 8)], 8)
        elif w & 0xFFE0FC00 == 0x4EE08400:
            r[32 + d] = vector(
                [(scalar(a) + scalar(b)) & MASK for a, b in zip(lanes(r[32 + n], 64), lanes(r[32 + m], 64))],
                64,
            )
        elif w & 0xFFE0FFE0 == 0x2A2003E0:
            r[d] = (~scalar(r[m])) & 0xFFFFFFFF
        elif w & 0xFFE0FC00 == 0x9AC02400:
            r[d] = shift(r[n], scalar(r[m]) % 64, 64, False)
        else:
            return super().special(w, pc, r)


def case(img, imports, addr, code, callee, width, tag, residue, valid, *, machine=Final):
    """Run the full memory model, optionally recording the progress proof's instruction trace."""
    s = machine(img, imports)
    s.width = width
    s.compressor = callee
    wide = width == 128
    result_size = [48, 64, 28, 32][tag] if wide else 32
    state = symbolic("state", width // 2)
    block = symbolic("block", width)
    lowbits = bits(residue, width.bit_length() - 1) + tuple(
        ("low", i) for i in range(width.bit_length() - 1, 64)
    )
    highbits = tuple(("high", i) for i in range(64))
    ctx = (bytes_le(tag, 4) + symbolic("padding", 4) if wide else []) + state + block + bytes_le(lowbits, 8)
    if wide:
        ctx += bytes_le(highbits, 8)
    s.reg[0] = s.region("ctx", ctx)
    dest = s.region("out", symbolic("initial", result_size), mutable=True)
    if wide:
        s.reg[1] = s.region(
            "desc", bytes_le(dest, 8) + bytes_le(result_size if valid else OtherLength(result_size), 8)
        )
    else:
        s.reg[8] = dest
    # Wrong output widths include zero. During that path any access through
    # the output pointer must fail, even if it would leave the bytes unchanged.
    if not valid:
        s.regions["out"] = 0
    s.run(addr, code)
    s.regions["out"] = result_size
    outputs = s.bytes_at(dest, result_size)
    if not valid:
        require(
            not s.compressions and s.reg[0] == 0 and outputs == symbolic("initial", result_size),
            "wrong-width rejection",
        )
        return s.seen, None, None
    oldblock = block[:residue] + [128] + [0] * (width - 1 - residue)
    expected = []
    if residue >= width - (16 if wide else 8):
        expected.append((state, oldblock))
        state = symbolic("hash1", width // 2)
        oldblock = [0] * width
    bitlen = (bits(0, 3) + lowbits + (highbits if wide else ()))[: (128 if wide else 64)]
    oldblock[-len(bitlen) // 8 :] = bytes_le(bitlen, len(bitlen) // 8)[::-1]
    expected.append((state, oldblock))
    hashbytes = symbolic("hash" + str(len(expected)), width // 2)
    word = width // 16
    result = sum((hashbytes[i : i + word][::-1] for i in range(0, len(hashbytes), word)), [])[:result_size]
    require(not wide or s.reg[0] == 1, "success returned false")
    return s.seen, (s.compressions, outputs), (expected, result)


class GuardOverlap(ValueError):
    """A store or callee write overlaps the live stack guard."""


class GuardWrites:
    """Observe writes strictly between saving and reloading a caller's guard."""

    def __init__(self, image, imports, site, depth, events):
        super().__init__(image, imports)
        self.guard = site
        self.slot = site["fp_offset"] - site["frameDepth"]
        self.depth = depth
        self.saved = self.loaded = False
        self.events = events
        self.abstract = None

    def record(self, pc, p, size, kind):
        require(isinstance(p, Ptr) and p.region in ("stack", "out"), "unbound SHA write")
        end = p.offset + size
        if p.region == "stack":
            require(self.sp <= p.offset <= end <= 0, "unowned stack write")
            if size and p.offset < self.slot + 8 and self.slot < end:
                guard = f"guard [{self.slot},{self.slot+8})"
                if kind == "bzero":
                    raise GuardOverlap(f"{kind} at {pc:#x}: [{p.offset},{end}) intersects {guard}")
                raise GuardOverlap(f"{kind} at {pc:#x} overlaps {guard}")
        else:
            require(0 <= p.offset <= end <= self.regions["out"], "unowned output write")
        self.events.add((pc, kind, p.region, p.offset, size))

    def io(self, p, n, value=None):
        if value is not None and self.pc == self.guard["save"] + 12:
            require(value == Ptr("guard-value") and p == Ptr("stack", self.slot) and n == 8, "wrong saved canary")
            self.saved = True
        elif value is not None and self.saved and not self.loaded:
            if self.abstract is None:
                self.record(self.pc, p, n, "store")
            else:
                self.abstract.append((p, n))
        if value is None and self.pc == self.guard["checkAt"] + 12*self.guard["reversed_loads"]:
            require(self.saved and p == Ptr("stack", self.slot) and n == 8, "wrong checked canary")
            self.loaded = True
        return super().io(p, n, value)


class GuardedFinal(GuardWrites, Final):
    def cut(self, addr, code, pc):
        self.pc = addr + 4*pc
        return super().cut(addr, code, pc)

    def call(self, target):
        require(self.saved and not self.loaded, "callee outside protected interval")
        if self.imports.get(target) == "_bzero":
            self.record(self.pc, self.reg[0], scalar(self.reg[1]), "bzero")
        else:
            require(target == self.compressor, "unmodeled finalizer call")
            self.record(self.pc, self.reg[0], self.width // 2, "compress")
        self.abstract = []
        try:
            super().call(target)
        finally:
            self.abstract = None


def guarded_case(img, imports, site, raw, compressor, width, tag, residue, valid, events):
    """Run the full output check and collect the independent write trace."""
    machine = GuardedFinal(img, imports, site, None, events)
    seen, actual, expected = case(img, imports, site["start"], raw, compressor, width, tag, residue, valid,
                                 machine=lambda *_: machine)
    require(machine.saved and machine.loaded and actual == expected, "incomplete finalizer or changed output")
    return seen


def run(img, core, out):
    selected = [
        (i, f)
        for i, f in enumerate(core["fns"])
        if f["name"]["module"] in ("sha2", "sha512") and f["name"]["name"] == "finalize"
    ]
    require(
        binding_digest(core, [f for _, f in selected], source_locations=False)
        == "5a9a9efb7c13e78bdb74e68285f4d85023bc480040aed4ec726c0310aa9a1fba",
        "review source finalizer and padding",
    )
    ents = img.core_entries(core)
    imports, _ = linkage(img)
    rows = []
    module = ["import Std", "set_option maxRecDepth 3000"]
    for i, f in selected:
        mod = f["name"]["module"]
        width = 64 if mod == "sha2" else 128
        j = next(j for j, g in enumerate(core["fns"]) if g["name"] == {"module": mod, "name": "compress"})
        addr, code = ents[i]
        seen = set()
        classes = {}
        native = []
        source = []
        for tag in range(1 if width == 64 else 4):
            if width == 128:
                seen.update(case(img, imports, addr, code, ents[j][0], width, tag, 0, False)[0])
            for residue in range(width):
                reached, a, b = case(img, imports, addr, code, ents[j][0], width, tag, residue, True)
                seen.update(reached)
                require(a == b, "native SHA finalizer differs from Core padding, compression calls or digest")

                # A class contains the complete compression-call transcript and
                # output bit map. Equality of maps gives equality under every
                # assignment of message bits, counters and compression results.
                def key(x):
                    calls, data = x
                    return tuple((tuple(st), tuple(bl)) for st, bl in calls), tuple(data)

                for x, ids in [(a, native), (b, source)]:
                    k = key(x)
                    ids.append(classes.setdefault(k, len(classes)))
        require(len(seen) + 1 == len(code) // 4, "uncovered finalizer path")
        module.append(
            f"theorem finalize{i} (effects : Nat → List Bool) : ({native} : List Nat).map effects = ({source} : List Nat).map effects := rfl"
        )
        rows.append(
            {
                "name": mod + "::finalize",
                "reachable_words": len(seen),
                "residue_and_algorithm_cases": len(source),
                "requires_entries": [mod + "::compress"],
                "domain": "arbitrary valid SHA context and disjoint output; includes wrong output widths",
            }
        )
    out.mkdir(exist_ok=True, parents=True)
    src = out / "ShaFinal.lean"
    src.write_text("\n".join(module) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", out, "-o", src.with_suffix(".olean"), src],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ShaFinal"], cwd=FORMAL, env=env, check=True)
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    print(json.dumps(run(Image(a.image), json.loads(a.core.read_bytes()), a.out.resolve())))
