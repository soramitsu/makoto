"""Check optimized digest and schema-hash callers, including their inlined stream loops."""

import argparse
from core_binding import binding_digest
import json
import os
from pathlib import Path
import subprocess

from flow import linkage, signed
from macho import Image, require
from sha_bytes import Machine, Ptr, OtherLength, plus
from sha_final import bytes_le, symbolic
from sha_initial import initial

FORMAL = Path(__file__).resolve().parents[1] / "lean"


class Digest(Machine):
    def init_case(self, core, f, tag, empty, good):
        self.name = f["name"]["name"]
        parent = f["name"]["module"]
        self.wide = parent == "sha512"
        self.width = 128 if self.wide else 64
        self.tag = tag
        self.empty = empty
        self.good = good
        self.finished = False
        self.loop = False
        size = (
            [48, 64, 28, 32][tag]
            if self.wide
            else {"schema_hash": 16, "digest224": 28, "digest": 32}[self.name]
        )
        self.iv_fn = next(
            g
            for g in core["fns"]
            if g["name"] == {"module": "sha512" if self.wide else "sha2", "name": "new"}
        )
        self.iv = initial(core, self.iv_fn, tag if self.wide else None)
        self.state0 = list(self.iv[8:72] if self.wide else self.iv[:32])
        self.domain = []
        for st in f["body"]:
            xs = st["kind"].get("Let", {}).get("rv", {}).get("Array", [])
            if self.name == "digest224" and len(xs) == 8:
                self.state0 = sum((bytes_le(int(x["Const"]["Int"]["value"]), 4) for x in xs), [])
            if self.name == "schema_hash" and len(xs) == 20:
                self.domain = [int(x["Const"]["Int"]["value"]) for x in xs]
        require(self.name != "schema_hash" or len(self.domain) == 20, "schema domain missing")
        self.block0 = self.domain + [0] * (self.width - len(self.domain))
        self.length = 0 if empty else tuple(("inputLen", k) for k in range(64))
        self.original = symbolic("oldOut", size)
        self.destination = self.region("out", self.original, True)
        # The only instruction that reads input bytes is represented by the
        # checked induction at the loop cut. Its source pointer retains provenance.
        self.source = Ptr("input")
        desc = self.region("inputDesc", bytes_le(self.source, 8) + bytes_le(self.length, 8))
        if self.wide:
            self.cap = size if good else OtherLength(size)
            outdesc = self.region("outDesc", bytes_le(self.destination, 8) + bytes_le(self.cap, 8))
            self.reg.update({0: tag, 1: desc, 2: outdesc})
        else:
            self.reg.update({0: desc, 8: self.destination})
        self.after = (
            (self.state0, self.block0)
            if empty
            else (symbolic("postState", self.width // 2), symbolic("postBlock", self.width))
        )
        self.total = (
            self.length
            if not self.domain
            else (len(self.domain) if empty else tuple(("sumLength", k) for k in range(64)))
        )

    def cut(self, addr, code, pc):
        w = code[pc]
        if (
            w & 0xFFC00000 == 0x91000000
            and self.domain
            and not self.empty
            and self.reg.get(w >> 5 & 31) == self.length
        ):
            require(w >> 10 & 4095 == len(self.domain) and w & 31 != 31, "incorrect domain-prefixed length")
            self.reg[w & 31] = self.total
            return pc + 1
        if w & 0xFF000000 != 0xB4000000:
            return None
        require(not self.loop and self.reg[w & 31] == self.length, "guard on wrong input length")
        stop = pc + signed(w >> 5 & 0x7FFFF, 19)
        rr = dict(self.reg)
        k = pc + 1

        def move(op):
            d, n, m = op & 31, op >> 5 & 31, op >> 16 & 31
            require(d != 31, "streaming setup changes SP or discards its result")
            if op & 0xFFC00000 in (0x91000000, 0xD1000000):
                rr[d] = plus(
                    Ptr("stack", self.sp) if n == 31 else rr[n],
                    (-1 if op >> 30 & 1 else 1) * (op >> 10 & 4095),
                )
            elif op & 0xFFE0FFE0 == 0xAA0003E0:
                rr[d] = rr[m]
            elif op & 0xFFE00000 in (0x52800000, 0xD2800000):
                rr[d] = op >> 5 & 65535
            else:
                raise ValueError("unexpected streaming-loop setup")

        while code[k] >> 26 != 5:
            move(code[k])
            k += 1
        require(code[k] == 0x14000003, "invalid loop head")
        h = k + 1
        counter = code[h] & 31
        masked = code[h + 2] == {64: 0x92401509, 128: 0x92401909}[self.width]
        body = h + int(masked)
        byte_reg, index_reg = (10, 9) if masked else (9, 8)
        require(
            code[h] == 0xF1000400 | (counter << 5) | counter
            and rr[counter] == self.length
            and code[h + 1] == (0x54000180 if masked else 0x54000160)
            and stop == body + 12,
            "bad countdown",
        )
        load, store = code[body + 2 : body + 4]
        require(
            load & 0xFFFFFC1F == (0x38401400 | byte_reg) and rr[load >> 5 & 31] == self.source,
            "incorrect input byte/post-increment",
        )
        require(store & 0xFFE0FC1F == (0x38206800 | byte_reg) and store >> 16 & 31 == index_reg, "incorrect byte write/index")
        src_reg, dest_reg = load >> 5 & 31, store >> 5 & 31
        require(
            len({src_reg, dest_reg, counter}) == 3
            and all(19 <= r <= 28 for r in (src_reg, dest_reg, counter)),
            "streaming loop needs distinct callee-saved pointers and countdown",
        )
        dest = rr[dest_reg]
        require(
            rr[8] == len(self.domain)
            and code[body + 4 : body + 7] == [0x91000508, 0xF100011F | (self.width << 10), 0x54FFFF21 if masked else 0x54FFFF41],
            "incorrect block fill or compression threshold",
        )
        loop_regs = dict(rr)
        for reg, word in enumerate(code[body + 7 : body + 9]):
            # Both compression arguments are stable private-stack addresses.
            require(
                word & 0xFFC00000 in (0x91000000, 0xD1000000)
                and word >> 5 & 31 in (29, 31)
                and word & 31 == reg,
                "compression argument is not a frame-relative address",
            )
            move(word)
        bl = code[body + 9]
        require(
            bl >> 26 == 0x25
            and addr + 4 * (body + 9 + signed(bl & 0x3FFFFFF, 26)) == self.compressor
            and rr[1] == dest,
            "compressor or block argument mismatch",
        )
        require(code[body + 10 : stop] == [0xD2800008, 0x17FFFFF4 if masked else 0x17FFFFF5], "incorrect cursor reset")
        p, b = rr[0], rr[1]
        require(
            p.region == b.region == "stack"
            and (p.offset + self.width // 2 <= b.offset or b.offset + self.width <= p.offset),
            "private compress loans overlap",
        )
        require(
            self.bytes_at(p, self.width // 2) == self.state0 and self.bytes_at(b, self.width) == self.block0,
            "wrong digest initial state or domain separator",
        )
        if not self.empty:
            for q, bs in [(p, self.after[0]), (b, self.after[1])]:
                for i, v in enumerate(bs):
                    self.io(plus(q, i), 1, v)
            self.reg = loop_regs
            self.clear()
            # The source pointer and loop counter advance to the end and zero.
            # Opaque values prevent using either as an unrelated address/counter.
            self.reg[load >> 5 & 31] = Ptr("input-end")
            self.reg[counter] = 0
            self.seen.update(range(pc + 1, stop))
        self.masked = masked
        self.loop = True
        return stop

    def call(self, target):
        require(self.loop and not self.finished and target == self.finalizer, "unexpected digest call")
        p = self.reg[0]
        sk = 8 if self.wide else 0
        require(
            self.bytes_at(plus(p, sk), self.width // 2) == self.after[0]
            and self.bytes_at(plus(p, sk + self.width // 2), self.width) == self.after[1],
            "finalize received incorrect state",
        )
        require(self.io(plus(p, sk + self.width * 3 // 2), 8) == self.total, "wrong total length")
        self.finishbytes = symbolic("final", len(self.original) if self.wide else 32)
        if self.wide:
            require(
                self.io(p, 4) == self.tag and self.io(plus(p, 208), 8) == 0,
                "wrong SHA-512 domain or high length",
            )
            desc = self.reg[1]
            require(
                self.io(desc, 8) == self.destination and self.io(plus(desc, 8), 8) == self.cap,
                "changed result descriptor",
            )
            if self.good:
                for i, v in enumerate(self.finishbytes):
                    self.io(plus(self.destination, i), 1, v)
        else:
            for i, v in enumerate(self.finishbytes):
                self.io(plus(self.reg[8], i), 1, v)
        self.clear()
        if self.wide:
            self.reg[0] = int(self.good)
        self.finished = True

    def compare(self, a, b):
        if a == Ptr("positive-distance") and b == 27:
            self.c = True
            self.z = False
        elif isinstance(a, Ptr) and isinstance(b, Ptr) and a.region == b.region:
            super().compare(a.offset, b.offset)
        elif (
            isinstance(a, Ptr)
            and isinstance(b, Ptr)
            and a.region != b.region
            and "out" in (a.region, b.region)
        ):
            require({a.region, b.region} == {"out", "stack"}, "unknown memory regions")
            # The following address-order CSEL is used only to select the positive
            # difference. The two disjoint placements are both enumerated.
            self.z = False
            self.c = (a.region == "out") == self.out_above
        else:
            super().compare(a, b)

    def special(self, w, pc, r):
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        if w & 0xFFE0FC00 in (0xCB000000, 0xEB000000):
            a, b = r[n], r[m]
            require(isinstance(a, Ptr) and isinstance(b, Ptr), "unmodeled subtraction")
            if a.region == b.region:
                diff = (a.offset - b.offset) % 2**64
            else:
                # The disjoint private digest and ABI result are at least 28 bytes
                # apart; magnitude is observed solely by an unsigned comparison to 27.
                diff = Ptr(
                    "positive-distance" if (a.region == "out") == self.out_above else "negative-distance"
                )
            if w >> 29 & 1:
                self.compare(a, b)
            if d != 31:
                r[d] = diff
        elif w & 0xFFE00C00 == 0x9A800000:
            r[d] = r[n] if self.cc(w >> 12 & 15) else r[m]
        elif w & 0xFFFF0FE0 == 0x1A9F07E0:
            r[d] = int(not self.cc(w >> 12 & 15))
        else:
            return super().special(w, pc, r)


def run(img, core, out):
    chosen = [
        (i, f)
        for i, f in enumerate(core["fns"])
        if f["name"]["module"] in ("sha2", "sha256", "sha512")
        and f["name"]["name"] in ("digest", "digest224", "schema_hash")
    ]
    require(
        binding_digest(core, [f for _, f in chosen], source_locations=False)
        == "6efa932bc5aa819f198a0bc2ba6930b348a988f6cf4a9a8ae5b38606963267b9",
        "review signed digest composition",
    )
    entries = img.core_entries(core)
    imports, _ = linkage(img)
    rows = []
    module = ["import ShaUpdate", "import Std"]
    for i, f in chosen:
        mod = f["name"]["module"]
        name = f["name"]["name"]
        base = "sha512" if mod == "sha512" else "sha2"
        deps = {
            g["name"]["name"]: entries[j][0] for j, g in enumerate(core["fns"]) if g["name"]["module"] == base
        }
        seen = set()
        classes = {}
        native_map = []
        source_map = []
        loop_forms = set()
        for tag in range(4 if base == "sha512" else 1):
            for empty in (False, True):
                for good in (False, True) if base == "sha512" else (True,):
                    for above in (False, True) if name == "digest224" else (False,):
                        d = Digest(img, imports)
                        d.init_case(core, f, tag, empty, good)
                        d.out_above = above
                        d.compressor = deps["compress"]
                        d.finalizer = deps["finalize"]
                        if not good:
                            d.regions["out"] = 0
                        d.run(*entries[i])
                        d.regions["out"] = len(d.original)
                        seen.update(d.seen)
                        loop_forms.add(d.masked)
                        require(d.loop and d.finished, "missed stream or finish")
                        if name == "schema_hash":
                            actual = bytes_le(d.reg[0], 8) + bytes_le(d.reg[1], 8)
                        else:
                            actual = d.bytes_at(d.destination, len(d.original))
                        if base == "sha512":
                            require(d.reg[0] == int(good), "wrong digest result")
                        want = d.finishbytes[: len(d.original)] if good else d.original
                        for labels, table in ((actual, native_map), (want, source_map)):
                            row = tuple(labels)
                            table.append(classes.setdefault(row, len(classes)))
        require(source_map, "missing digest cases")
        width = 128 if base == "sha512" else 64
        require(len(loop_forms) == 1, "inconsistent streaming-loop form")
        masked = loop_forms.pop()
        k = width.bit_length() - 1
        bound = f" (bound : s.used < 2^{k})" if masked else ""
        machine = f"maskedNative {k}" if masked else f"native {width}"
        proof = f"masked_loop {k} compress input 0 n s bound" if masked else f"loop {width} compress input 0 n s"
        module.append(
            f"theorem stream{i} {{S B O : Type}} (compress : S → (Nat → B) → S) "
            f"(input : Nat → B) (s : Norito.Native.ShaUpdate.Acc S B){bound} (n : Nat) "
            f"(finish : Norito.Native.ShaUpdate.Acc S B → O) : "
            f"finish (Norito.Native.ShaUpdate.{machine} compress input 0 s n) = "
            f"finish ((List.range' 0 n).foldl (fun t j => "
            f"Norito.Native.ShaUpdate.step {width} compress t (input j)) s) := "
            f"congrArg finish (Norito.Native.ShaUpdate.{proof})"
        )
        module.append(
            f"theorem digest{i} (interpret : Nat → List Bool) : "
            f"({native_map} : List Nat).map interpret = ({source_map} : List Nat).map interpret := rfl"
        )
        rows.append(
            {
                "name": mod + "::" + name,
                "reachable_words": len(seen),
                "requires_entries": [base + "::update", base + "::finalize", base + "::compress"],
                "domain": "valid disjoint input/result ABI; arbitrary length and baselines, including all output widths for SHA-512",
            }
        )
    out.mkdir(exist_ok=True, parents=True)
    src = out / "ShaDigest.lean"
    src.write_text("\n".join(module) + "\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(out.parent / "sha-update")]))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", out, "-o", src.with_suffix(".olean"), src],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ShaDigest"], cwd=FORMAL, env=env, check=True)
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    print(json.dumps(run(Image(a.image), json.loads(a.core.read_bytes()), a.out.resolve())))
