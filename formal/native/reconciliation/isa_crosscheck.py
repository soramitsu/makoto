#!/usr/bin/env python3
"""Compare a pinned Mach-O image against independently decoded ARM64 effects.

    python3.12 -m pip install capstone==5.0.9 unicorn==2.1.4 z3-solver==5.5.0.0
    python3.12 -OB formal/native/reconciliation/isa_crosscheck.py \
        --image target/services-02/niuepay-collected/chain/measure --mutations

Executable bytes are inputs to the emulator and disassembler only. For the
pinned ranges we check individual steps, including access order, without
assuming those states are reachable. The emulator comparison is finite.
The separate symbolic check concerns the projections used by adaptive_cpu.
Neither check models exceptions, speculation, faults or concurrent memory.
"""
import argparse
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
from random import Random
import struct

import capstone as cs
import unicorn as uc
from unicorn import arm64_const as regs
import z3 as z

if __package__:
    from .path_evidence import read_regular
    from . import isa_crosscheck_symbolic as symbolic
    from .isa_crosscheck_spec import Difference, Effects, check, const
else:
    from path_evidence import read_regular
    import isa_crosscheck_symbolic as symbolic
    from isa_crosscheck_spec import Difference, Effects, check, const


# Unslid addresses and file offsets are bound by LinkedMachProof and the
# qualification report. Read directly from a complete pinned file here.
BASE = 0x100000000
DATA = 0x230000000
PAGE = 4096
SEED = 8923061
IMAGES = {
    "b4199e4afda2724dc80dbb2f1f7f5562a9a0cc3a167855d5a600a8e22bce6052",
    "ef043f1f1f51f45bef27c17fa5f2a690fd10e7f16fe32a7eeaacba215958cfe8",
}
REGIONS = {
    "closure": (0x3080, 281, "5dfa17216e9bafd1263743d121675b1995fbacb8e36c058eb35703136955fa73"),
    "adapter": (0x1098c, 77, "c077971cd52228f443ff1305a20ee05e044cbf8ad66f1279e7e21e0385f3c693"),
    "batch": (0x449d0, 989, "d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180"),
}
BANK = {
    key: getattr(regs, "UC_ARM64_REG_" + key.upper())
    for key in [*(f"x{j}" for j in range(31)), *(f"q{j}" for j in range(32)), "sp", "nzcv", "pc"]
}


def image(path):
    return image_regions(read_regular(path, 0x84000, "unrecognized chain image"))


def image_regions(data):
    digest = sha256(data).hexdigest()
    check(len(data) <= 0x84000 and digest in IMAGES, "unrecognized chain image")
    result = {}
    for name, (offset, count, pin) in REGIONS.items():
        code = data[offset:offset + 4*count]
        check(len(code) == count*4 and sha256(code).hexdigest() == pin,
              "different instruction region " + name)
        result[name] = code
    return digest, result


def decode(code, address):
    dis = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_ARM)
    dis.detail = True
    result = []
    for ins in dis.disasm(code, address):
        start = 4 * len(result)
        check(ins.size == 4 and ins.address == address + start and ins.bytes == code[start:start+4],
              "instruction offset or bytes changed")
        result.append(Effects(ins))
    check(len(result) * 4 == len(code), "partial disassembly")
    return result


def trials(seed):
    rng = Random(seed)

    def pattern(i, bits):
        if i < 8:
            v = [0, 1, -1, 1 << 32, 1 << 63, (1 << 63)-1, 1 << 31, (1 << 31)-1][i]
            return v % (1 << 64) * (1 if bits == 64 else 1 + 2**64)
        return rng.getrandbits(bits)

    for i in range(16):
        inputs = {key: pattern(i, 128 if key.startswith("q") else 64) for key in BANK}
        # Vary all four incoming flags. The final eight trials have
        # independent data registers, including both halves of Q registers.
        inputs.update(sp=DATA + 0x600, nzcv=(i*5) % 16)
        yield inputs, rng.randbytes(PAGE)


class SingleStep:
    def __init__(self, bodies):
        self.cpu = cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
        cpu.mem_map(DATA, PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        # No host code runs at any direct or return destination.
        cpu.mem_map(BASE, 0x50000, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
        for name, body in bodies.items():
            cpu.mem_write(BASE + REGIONS[name][0], body)
        self.events = []

        def record(machine, kind, address, size, value, opaque):
            self.events.extend((kind == uc.UC_MEM_WRITE, address + j) for j in range(size))

        cpu.hook_add(uc.UC_HOOK_MEM_READ | uc.UC_HOOK_MEM_WRITE, record)
        self.inputs = list(trials(SEED))

    def run(self, effect, label):
        cpu = self.cpu
        outcomes = set()
        for trial, (original, page) in enumerate(self.inputs):
            before = dict(original, pc=effect.ins.address)
            if effect.ins.mnemonic == "ret":
                before["x30"] = BASE + 0x2000 + trial*4
            if effect.base:
                before[effect.base] = DATA + 0x600
                if effect.index:
                    before[effect.index] = (trial * 17) % 256
            cpu.reg_write_batch([(reg, before[key] << (28 if key == "nzcv" else 0))
                                 for key, reg in BANK.items()])
            self.events.clear()
            if effect.memory:
                cpu.mem_write(DATA, page)
            cpu.emu_start(effect.ins.address, BASE + 0x49000, count=1)
            after = dict(zip(BANK, cpu.reg_read_batch(list(BANK.values())), strict=True))
            after["nzcv"] >>= 28
            outcomes.add(after["pc"])

            args = [(term, const(before[key], term.size())) for key, term in effect.inputs.items()]

            def value(expr):
                return z.simplify(z.substitute(expr, *args)).as_long()

            def compare(what, actual, expected):
                if actual != expected:
                    raise Difference(f"{label} trial {trial}: {what} mismatch")

            events = []
            expected_page = bytearray(page)
            for event in effect.memory:
                address = value(event.address)
                lo, hi = address - DATA, address - DATA + event.size
                check(0 <= lo < hi <= PAGE, f"{label}: invalid memory instance")
                events.extend((event.write, address + j) for j in range(event.size))
                if event.write:
                    expected_page[lo:hi] = value(event.value).to_bytes(event.size, "little")
                else:
                    word = int.from_bytes(page[lo:hi], "little")
                    args.append((event.value, const(word, event.value.size())))
            compare("access trace", self.events, events)
            if events:
                compare("data memory", cpu.mem_read(DATA, PAGE), expected_page)
            before.update({key: value(expr) for key, expr in effect.changes.items()})
            for key in BANK:
                compare(key, after[key], before[key])
        if effect.conditional:
            check(len(outcomes) == 2, f"{label}: untested conditional edge")

    def region(self, name, effects):
        for j, effect in enumerate(effects):
            self.run(effect, f"{name}[{j}] {effect.ins.mnemonic}")
        return dict(words=len(effects), steps=len(effects)*len(self.inputs),
                    conditional_branches=sum(e.conditional for e in effects),
                    memory_instructions=sum(bool(e.memory) for e in effects))


# Execute altered words against the original effects. For the batch also
# decode each altered word and ask for a symbolic difference witness.
CONTROLS = {
    # (region, word): (original, replacement, expected mismatch)
    ("closure", 19): (0x94003630, 0x94003631, "pc"),
    ("closure", 267): (0xa900266a, 0xa900266b, "data memory"),
    ("adapter", 1): (0x54000082, 0x54000083, "pc"),
    ("adapter", 10): (0xf940090a, 0xf9400d0a, "access trace"),
    ("adapter", 74): (0x910283ff, 0x9102c3ff, "sp"),
    ("batch", 24): (0x6db63bef, 0x6db6bbef, "access trace"),
    ("batch", 85): (0xf8687a99, 0xf8686a99, "access trace"),
    ("batch", 92): (0x350068d1, 0xb50068d1, "pc"),
    ("batch", 93): (0xeb100331, 0xcb100331, "nzcv"),
    ("batch", 166): (0xa9000c1e, 0xa9000c1f, "data memory"),
    ("batch", 172): (0x4ddfc100, 0x4d40c100, "x8"),
    ("batch", 174): (0x6e017800, 0x6e017000, "q0"),
    ("batch", 179): (0x6f08a422, 0x2f08a422, "q2"),
}


def controls(bodies, effects):
    bad = {name: bytearray(data) for name, data in bodies.items()}
    for (name, idx), (old, new, _) in CONTROLS.items():
        check(struct.unpack_from("<I", bad[name], idx*4) == (old,), "wrong mutation target")
        struct.pack_into("<I", bad[name], idx*4, new)
    broken = SingleStep({k: bytes(v) for k, v in bad.items()})
    failures = {}
    for (name, idx), (_, _, reason) in CONTROLS.items():
        label = f"{name}[{idx}]"
        try:
            broken.run(effects[name][idx], label)
        except Difference as error:
            check(str(error).endswith(f": {reason} mismatch"), str(error))
            failures[label] = str(error)
        else:
            raise ValueError("undetected change to " + label)
    pending = {j for name, j in CONTROLS if name == "batch"}
    counterexamples = []
    words = struct.unpack("<989I", bodies["batch"])
    for pc, state in symbolic.contexts(words):
        if pc not in pending:
            continue
        pending.remove(pc)
        location = BASE + REGIONS["batch"][0] + 4*pc
        changed, = decode(bytes(bad["batch"][pc*4:pc*4+4]), location)
        try:
            symbolic.equivalent(state, pc, words[pc], changed)
        except Difference:
            counterexamples.append(pc)
        else:
            raise ValueError(f"no symbolic witness at batch[{pc}]")
    check(not pending, "missing mutation")
    return {"unicorn": failures, "symbolic_counterexamples": sorted(counterexamples)}


def audit(path, mutations):
    digest, bodies = image(path)
    effects = {k: decode(v, BASE + REGIONS[k][0]) for k, v in bodies.items()}
    emu = SingleStep(bodies)
    regions = {}
    for name, effects_list in effects.items():
        regions[name] = dict(sha256=REGIONS[name][2], **emu.region(name, effects_list))
    result = {
        "image_sha256": digest,
        "versions": {"capstone": version("capstone"), "unicorn": uc.__version__,
                     "z3": z.get_version_string()},
        "single_step": {"seed": SEED, "trials": len(emu.inputs), "regions": regions},
        "symbolic_batch": symbolic.audit(bodies["batch"], effects["batch"]),
        "scope": [
            "Finite Unicorn single steps cover integer and vector registers, SP, PC, NZCV and data accesses.",
            "Z3 compares Capstone effects with adaptive_cpu at each batch word in typed contexts.",
            "This projection checks C and Z only. It assumes the ABI objects and cut invariants.",
            "No proof of the decoders, hardware, exceptions, concurrency or a whole-run access trace.",
        ],
    }
    if mutations:
        result["controls"] = controls(bodies, effects)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    print(json.dumps(audit(options.image, options.mutations), indent=2))
