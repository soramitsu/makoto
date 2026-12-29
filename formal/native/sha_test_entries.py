"""Prove that the closed SHA and schema tests return with no effect on caller memory."""

from collections import defaultdict
import os
from pathlib import Path
import subprocess

from macho import linkage, require, words
from sha_bytes import Machine, Ptr, plus, scalar, pack
from sha_final import GuardOverlap, symbolic

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


class Test(Machine):
    step_limit = 12000

    def __init__(self, img, imports, targets):
        super().__init__(img, imports)
        self.targets = targets
        self.calls = []
        self.insns = 0
        self.writes = []

    def io(self, p, n, value=None):
        if (
            isinstance(p, Ptr)
            and p.region == "stack"
            and value is None
            and self.sp <= p.offset
            and p.offset + n <= 0
        ):
            for j in range(n):
                self.memory.setdefault(
                    ("stack", p.offset + j), tuple((f"private{p.offset + j}", k) for k in range(8))
                )
        if value is not None:
            require(isinstance(p, Ptr) and p.region == "stack", "non-private test write")
            self.writes.append((self.sp, p.offset, n))
        return super().io(p, n, value)

    def cut(self, addr, code, pc):
        self.insns += 1
        return None

    def special(self, w, pc, r):
        if w & 0xFFFFFFE0 == 0x6F00E400:
            r[32 + (w & 31)] = 0
        elif w & 0xBFF8FC00 == 0x0F00E400:
            byte = ((w >> 16 & 7) << 5) | (w >> 5 & 31)
            r[32 + (w & 31)] = int.from_bytes(bytes([byte]) * (16 if w >> 30 & 1 else 8), "little")
        else:
            super().special(w, pc, r)

    def call(self, target):
        name = self.targets.get(target)
        require(name is not None, "unproved SHA test call")
        self.calls.append(name)
        read = []
        write = []

        def span(p, n, mutable=False):
            require(isinstance(n, int) and 0 <= n <= 65535, "outside signed length domain")
            if isinstance(p, Ptr):
                require(
                    p.region == "stack" and (n == 0 or self.sp <= p.offset and p.offset + n <= 0),
                    "invalid stack loan",
                )
                (write if mutable else read).append((p.offset, p.offset + n))
            else:
                require(not mutable and isinstance(p, int), "write outside private frame")
                self.img.read(p, n)
            return p, n

        def desc(p, mutable=False):
            span(p, 16)
            return span(self.io(p, 8), scalar(self.io(plus(p, 8), 8)), mutable)

        def result(p, n):
            for i, b in enumerate(symbolic("call" + str(len(self.calls)), n)):
                self.io(plus(p, i), 1, b)

        mod, fn = name.split("::")
        wide = mod == "sha512"
        if fn == "compress":
            size = 128 if wide else 64
            p, n = span(self.reg[0], size // 2, True)
            span(self.reg[1], size)
            result(p, n)
            self.clear()
            self.reg[0] = 0
        elif fn == "finalize":
            span(self.reg[0], 216 if wide else 104)
            if wide:
                tag = scalar(self.io(self.reg[0], 4))
                require(0 <= tag < 4, "invalid SHA algorithm")
                p, n = desc(self.reg[1], True)
                good = n == [48, 64, 28, 32][tag]
            else:
                p, n = span(self.reg[8], 32, True)
                good = True
            if good:
                result(p, n)
            self.clear()
            if wide:
                self.reg[0] = int(good)
        elif fn in ("digest", "digest224", "schema_hash"):
            desc(self.reg[1] if wide else self.reg[0])
            if wide:
                tag = scalar(self.reg[0])
                require(0 <= tag < 4, "bad SHA digest algorithm")
                p, n = desc(self.reg[2], True)
                good = n == [48, 64, 28, 32][tag]
            elif fn == "schema_hash":
                good = False
            else:
                p, n = span(self.reg[8], 28 if fn == "digest224" else 32, True)
                good = True
            if good:
                result(p, n)
            self.clear()
            if wide:
                self.reg[0] = int(good)
            if fn == "schema_hash":
                for j in (0, 1):
                    self.reg[j] = pack(tuple((f"schema{len(self.calls)}", 64 * j + k) for k in range(64)))
        else:
            raise ValueError("unhandled SHA test callee")
        for i, (a, b) in enumerate(write):
            for c, d in read + write[i + 1 :]:
                require(a == b or c == d or b <= c or d <= a, "overlapping SHA test loans")


def fixture_store(w):
    return (w >> 22 & 1) == 0 and (w & 0x3a000000 == 0x28000000 or
                                  w & 0x3b000000 in (0x39000000, 0x38000000))


class GuardedFixture(Test):
    """Observe every private store and writable callee argument while the guard is live."""

    def __init__(self, img, imports, targets, site, depth):
        super().__init__(img, imports, targets)
        self.site = site
        self.depth = depth
        self.slot = site["fp_offset"]-site["frameDepth"]
        self.saved = False
        self.checked = False
        self.active = None
        self.observed = defaultdict(set)
        self.sites = defaultdict(set)
        self.writes_this_step = []
        self.calling = False
        self.dynamic_stores = 0

    def check_range(self, p, n, kind):
        require(isinstance(p, Ptr) and p.region == "stack" and self.sp <= p.offset <= p.offset+n <= 0,
                f"{kind}: invalid private range")
        if n and p.offset < self.slot+8 and self.slot < p.offset+n:
            raise GuardOverlap(f"{kind} at {self.current:#x} crosses guard [{self.slot},{self.slot+8}) "
                               f"with write [{p.offset},{p.offset+n})")

    def cut(self, addr, code, pc):
        if self.active is not None:
            site, base, index = self.active
            require(self.writes_this_step, "memory store has no observed write")
            self.observed[site].add((base, index, tuple(self.writes_this_step)))
            self.dynamic_stores += 1
        self.writes_this_step = []
        self.active = None
        self.current = addr+4*pc
        w = code[pc]
        if self.saved and not self.checked and fixture_store(w):
            rn = w >> 5 & 31
            base = Ptr("stack", self.sp) if rn == 31 else self.reg[rn]
            require(isinstance(base, Ptr) and base.region == "stack", "store base not private")
            index = scalar(self.reg[w >> 16 & 31]) if w & 0x3b200000 == 0x38200000 else 0
            self.active = (self.current, base.offset, index)
        return super().cut(addr, code, pc)

    def io(self, p, n, value=None):
        if value is not None and self.current == self.site["save"]+12:
            require(p == Ptr("stack", self.slot) and value == Ptr("guard-value") and n == 8,
                    "incorrect saved process guard")
            self.saved = True
        elif value is not None and self.saved and not self.checked and not self.calling:
            require(self.active is not None, "unclassified caller write")
            self.check_range(p, n, "caller store")
            self.writes_this_step.append((p.offset, n))
        elif value is None and self.current == self.site["checkAt"]+12*self.site["reversed_loads"]:
            require(self.saved and p == Ptr("stack", self.slot) and n == 8, "incorrect guard reload")
            self.checked = True
        return super().io(p, n, value)

    def call(self, target):
        require(self.saved and not self.checked and self.sp == -self.depth, "unexpected SHA call frame")
        mod, fn = self.targets[target].split("::")
        wide = mod == "sha512"
        writable = []

        def loan(p, n, kind):
            self.check_range(p, n, kind)
            writable.append((kind, p.offset, n))

        if fn == "compress":
            loan(self.reg[0], 64 if wide else 32, "X0 mutable compressor state")
        elif wide and fn in ("finalize", "digest"):
            reg = 1 if fn == "finalize" else 2
            desc = self.reg[reg]
            loan(self.io(desc, 8), scalar(self.io(plus(desc, 8), 8)), f"X{reg} mutable output slice")
        elif not wide and fn in ("digest", "finalize", "digest224"):
            loan(self.reg[8], 28 if fn == "digest224" else 32, "X8 indirect result")
        else:
            require(mod == "sha256" and fn == "schema_hash", "unrecognized SHA fixture call")
        self.sites[self.current, target].add(tuple(writable))
        self.calling = True
        try:
            super().call(target)
        finally:
            self.calling = False


def run(img, core, out, available):
    ents = img.core_entries(core)
    imports, _ = linkage(img)
    names = {
        v[0]: core["fns"][i]["name"]["module"] + "::" + core["fns"][i]["name"]["name"]
        for i, v in ents.items()
    }
    module = [
        "import PrivateWrites",
        "open Norito.Native.PrivateWrites",
        "set_option maxRecDepth 32000",
        "set_option maxHeartbeats 2000000",
    ]
    rows = []
    expected = {"sha2::known_answers_and_padding", "sha2::incremental_across_blocks", "sha2::sha224_known_answer",
                "sha512::widths_and_padding", "sha512::split_message_and_bad_width",
                "sha256::schema_digest_block_boundaries"}
    prefix_test = "sha512::update_prefix_respects_extent_and_preserves_state_on_refusal"
    if "sha512::update_prefix" in names.values():
        expected.add(prefix_test)
    for i, (addr, data) in ents.items():
        f = core["fns"][i]
        if not f["test"] or f["name"]["module"] not in ("sha2", "sha512", "sha256"):
            continue
        require(
            f["params"] == [] and f["ret"] == "Unit" and not f["effects"] and not f["requires"],
            "not a closed total Unit",
        )
        test = Test(img, imports, names)
        test.run(addr, data)
        require(test.reg[0] == 0 and set(test.calls) <= available, "unproved closed test return or callee")
        # Fresh arbitrary output labels and the original symbolic caller registers
        # remain unconstrained throughout. Every encountered branch resolved.
        bound = min([w[0] for w in test.writes] or [0])
        # Keep each literal short enough for kernel evaluation of the trace.
        parts = []
        for offset in range(0, len(test.writes), 20):
            part = f"writes{i}_{offset}"
            module.append(f"def {part} : List Store := " + str(test.writes[offset : offset + 20]))
            module.append(f"theorem {part}_valid : {part}.all (valid ({bound})) = true := by decide +kernel")
            parts.append(part)
        whole = " ++ ".join(parts) or "[]"
        module.append(f"def writes{i} : List Store := {whole}")
        proof = "rfl"
        if parts:
            lemmas = ", ".join(part + "_valid" for part in parts)
            proof = f"by simp only [writes{i}, List.all_append, {lemmas}, Bool.and_self]"
        module.append(f"theorem valid{i} : writes{i}.all (valid ({bound})) = true := {proof}")
        if names[addr] == prefix_test:
            # All fixture assertions fold away in this release. Bind the two
            # linked words, the Unit register and the absence of memory writes.
            require(test.insns == 2 and not test.calls and not test.writes, "new SHA fixture shape")
            module += [f"def prefixFixture : List Nat := {words(data)}",
                       "theorem prefixFixtureUnit : prefixFixture = [0x52800000,0xd65f03c0] := by decide +kernel"]
            mutated = Test(img, imports, names)
            mutated.run(addr, (0x52800020).to_bytes(4,"little") + data[4:])
            require(mutated.reg[0] == 1, "nonzero Unit mutation was missed")
        module.append(
            f"theorem test{i}_confinement (i : Int) (ext : i < ({bound}) ∨ 0 ≤ i) "
            f"(arbitrary mem : Int → UInt8) : (writes{i}.foldl (put arbitrary) mem) i = mem i := "
            f"confined writes{i} ({bound}) i valid{i} ext arbitrary mem"
        )
        rows.append(
            {
                "name": names[addr],
                "reachable_words": len(test.seen),
                "executed_steps": test.insns,
                "requires_entries": sorted(set(test.calls)),
                "domain": "closed, total unit entry; private nonwrapping stack, stable canary, valid callee loans",
                "proof": "symbolic private-state execution, conventional zero Unit ABI, certified source totality",
            }
        )
    require({row["name"] for row in rows} == expected, "missing or unknown closed SHA tests")
    out.mkdir(exist_ok=True, parents=True)
    src = out / "ShaTests.lean"
    src.write_text("\n".join(module) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        [
            "lean",
            "-DwarningAsError=true",
            "-R",
            HERE,
            "-o",
            out / "PrivateWrites.olean",
            HERE / "PrivateWrites.lean",
        ],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", out, "-o", src.with_suffix(".olean"), src],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ShaTests"], cwd=FORMAL, env=env, check=True)
    return rows
