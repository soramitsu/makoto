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
import sys

import capstone as cs
import unicorn as uc
from unicorn import arm64_const as regs
import z3 as z

if __package__:
    from . import isa_crosscheck_symbolic as symbolic
    from .isa_crosscheck_spec import Difference, Effects, check, const
else:
    import isa_crosscheck_symbolic as symbolic
    from isa_crosscheck_spec import Difference, Effects, check, const


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import read_regular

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


SAIL_COMMIT = "329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8"
SAIL_SHA256 = "f46630385fb146b2f74254566a16528ae2c26d41246fca84beeb49a8d35c7fc8"
SAIL_CLAUSES = 1036


def sail_query(mode, *inputs):
    from core_binding import encoded, run_checker
    data = [item if isinstance(item, bytes) else encoded(item) for item in inputs]
    return json.loads(run_checker("reconciliation/sail_masks", [mode], data))


def spellings():
    path = Path(__file__).with_name("sail_masks") / "spellings.json"
    return {int(tag): names for tag, names in json.loads(path.read_bytes()).items()}


def sail_decode(source, scope, effects, aliases):
    words = [[int.from_bytes(op.ins.bytes, "little"), op.ins.mnemonic] for op in effects]
    return sail_query("decode", source, dict(scope=scope, words=words, spellings=aliases))


def compare_ext(effect, fields):
    # The independent bit-vector interpreter supplies the actual state.
    dst, lanes = sail_query("ext", fields)
    check(set(effect.changes) == {"pc", dst} and not effect.memory, "unexpected EXT state")
    result = z.Concat(*(z.Extract(low+7, low, z.BitVec(reg, 128)) for reg, low in lanes))
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=30000)
    solver.add(result != effect.changes[dst])
    check(solver.check() == z.unsat, "wrong EXT byte order")


def compare_sail(path, regions):
    raw = read_regular(path, 3*1024*1024, "invalid Sail file")
    effects = [effect for ops in regions.values() for effect in ops]
    report = sail_decode(raw, "base", effects, spellings())
    for index, fields in report.pop("observations"):
        compare_ext(effects[index], fields)
    return report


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


# Use the same native changes for the emulator, symbolic steps and SLEIGH.
def control_words():
    from core_binding import run_checker

    edits = json.loads(run_checker("reconciliation/isa_checks", ["changes"], []))
    indexed = {(name, pc): (old, new, reason) for name, pc, old, new, reason in edits}
    check(len(indexed) == len(edits) == 13, "missing instruction mutation")
    return indexed


class StepReader:
    """Execute native requests against the actual independent readers."""

    def observe(self, command, *args):
        from tempfile import TemporaryDirectory

        if command == "run":
            name, pc, word, tested = args
            effect, = decode(struct.pack("<I", word), BASE + REGIONS[name][0] + 4*pc)
            return SingleStep({name: bytes(4*pc) + struct.pack("<I", tested)}).run(effect, name)
        if command == "symbolic":
            pc, word, tested, head, scalar, vector, pointer = args
            sym = symbolic
            proof = sym.proof
            before = (proof.invariant(head, proof.D, proof.I) if head else
                      sym.cpu.CPU(proof.LENS, proof.S, proof.ROW, None, symbolic.FRAME))
            before.x.update({j: sym.variable(j) for j in scalar})
            before.v.update({j: sym.variable(f"vec{j}", 128) for j in vector})
            if pointer:
                before.x[8] = sym.cpu.Address("data", 0)
            effect, = decode(struct.pack("<I", tested), BASE + REGIONS["batch"][0] + 4*pc)
            sym.equivalent(before, pc, word, effect)
            return
        if command == "image":
            with TemporaryDirectory() as folder:
                path = Path(folder) / "measure"
                path.write_bytes(b"\xff" * args[0])
                return image(path)
        if command == "decode":
            return decode(bytes(args[0]), BASE)
        if command == "unrecorded":
            proof = symbolic.proof
            state = symbolic.Step(proof.invariant(args[0], proof.D, proof.I))
            prior = state.fork()
            state.out[args[1]] = symbolic.variable("unrecorded")
            return list(state.memory_state(prior))
        if command == "extend":
            return symbolic.path_bits(z.SignExt(args[1], const(args[0], 8)))
        if command == "shift":
            return symbolic.path_bits(const(args[0], 8) << args[1])
        if command == "symbolic_shift":
            return symbolic.path_bits(const(1, 8) << z.BitVec("unknown_width", 8))
        if command == "selector":
            count, invert = args
            kinds = [z.BitVec(f"byte_{i}", 8) for i in range(257)]
            terms = [z.If(a == b, const(0), const(1)) for a, b in zip(kinds, kinds[1:])]
            if invert:
                terms[-1] = z.If(kinds[-2] == kinds[-1], const(1), const(0))
            return symbolic.selector(z.Sum(*terms[:count]), kinds)
        if command == "proof":
            with TemporaryDirectory() as folder:
                directory = Path(folder)
                (directory / "problem.cnf").write_bytes(symbolic.dimacs(z.BoolVal(False)))
                (directory / "refutation.lrat").write_bytes(args[1].encode())
                return symbolic.certify(z.BoolVal(args[0]), directory, None, 1)
        raise ValueError("unknown step request")


def exercise(suite):
    """Keep expected answers in Makoto. Only observations cross back."""
    from core_binding import encoded, run_checker

    if suite == "steps":
        reader = StepReader()
    else:
        from importlib import import_module
        module = {"safety": "isa_memory", "architecture": "isa_runtime",
                  "external": "isa_sleigh", "relocated": "isa_sleigh"}[suite]
        adapter = import_module("." + module, __package__) if __package__ else import_module(module)
        reader = adapter.CounterReader() if suite == "relocated" else adapter.Reader()
    package = "reconciliation/isa_checks"
    fixture = Path(__file__).resolve().parent / "isa_checks/summary.json"
    inputs = [fixture.read_bytes()] if suite == "relocated" else []
    observations = []
    for row in json.loads(run_checker(package, ["requests", suite], inputs)):
        try:
            observations.append(reader.observe(*row))
        except Difference as error:
            observations.append("Difference: " + str(error))
        except ValueError as error:
            observations.append(str(error))
    return run_checker(package, ["check", suite], [encoded(observations)]).decode()


def controls(bodies, effects):
    changes = control_words()
    bad = {name: bytearray(data) for name, data in bodies.items()}
    for (name, idx), (old, new, _) in changes.items():
        check(struct.unpack_from("<I", bad[name], idx*4) == (old,), "wrong mutation target")
        struct.pack_into("<I", bad[name], idx*4, new)
    broken = SingleStep({k: bytes(v) for k, v in bad.items()})
    failures = {}
    for (name, idx), (_, _, reason) in changes.items():
        label = f"{name}[{idx}]"
        try:
            broken.run(effects[name][idx], label)
        except Difference as error:
            check(str(error).endswith(f": {reason} mismatch"), str(error))
            failures[label] = str(error)
        else:
            raise ValueError("undetected change to " + label)
    pending = {j for name, j in changes if name == "batch"}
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


def audit_access(path, mutations=False):
    """Observe the decoded effects and the mutations selected by Makoto."""
    from core_binding import run_checker
    if __package__:
        from . import isa_caller as caller, isa_memory as mem
    else:
        import isa_caller as caller
        import isa_memory as mem

    digest, bodies = image(path)
    code = {name:mem.decode(data, REGIONS[name][0]) for name, data in bodies.items()}
    batch = mem.Analysis(code["batch"]).run()
    chain = caller.Caller(code["closure"], code["adapter"]).run()
    spans = mem.span_results()
    mem.checked_spans(spans)
    answers = [digest, z.get_version_string(), spans, batch, chain]
    package = "reconciliation/isa_checks"
    if mutations:
        inputs = [bodies[key] for key in ("batch", "adapter", "closure")]
        edits = json.loads(run_checker(package, ["access-edits"], inputs))
        faults = []
        for name, pc, word, start in edits:
            modified = dict(code)
            modified[name] = code[name].copy()
            address = REGIONS[name][0]+4*pc
            modified[name][pc], = mem.decode(struct.pack("<I", word), address)
            try:
                if name == "batch":
                    mem.Analysis(modified[name]).explore(start)
                else:
                    caller.Caller(modified["closure"], modified["adapter"]).run()
            except ValueError as error:
                faults.append(str(error))
            else:
                faults.append(None)
        answers.append(faults)
    raw = run_checker(package, ["access-report"], [bodies["batch"], json.dumps(answers).encode()])
    return json.loads(raw)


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
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--image", type=Path)
    suites = ("steps", "safety", "architecture", "external", "relocated")
    mode.add_argument("--controls", choices=("all", *suites),
                      help="run standalone checks on synthetic inputs with self-hosted Makoto")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--safety", action="store_true", help="check batch access, ABI and address spans")
    parser.add_argument("--paths", action="store_true", help="replay the independent batch paths")
    parser.add_argument("--proof", type=Path, help="existing replay directory, or new with --cadical")
    parser.add_argument("--cadical", type=Path, help="trusted prover for new path evidence")
    parser.add_argument("--timeout", type=int, help="per-goal timeout in seconds, default 600")
    options = parser.parse_args()
    if options.paths:
        if not options.image or not options.proof or options.safety or options.mutations:
            parser.error("--paths requires --image and --proof and excludes --safety and --mutations")
        timeout = 600 if options.timeout is None else options.timeout
        check(0 < timeout <= 3600, "invalid timeout")
        image_hash, bodies = image(options.image)
        entry = BASE + REGIONS["batch"][0]
        operations = decode(bodies["batch"], entry)
        report = symbolic.replay_paths(operations, entry, options.proof, options.cadical, timeout)
        print(json.dumps(dict(report, image_sha256=image_hash,
                              batch_sha256=sha256(bodies["batch"]).hexdigest()), indent=2))
        sys.exit(0)
    if options.proof or options.cadical or options.timeout is not None:
        parser.error("--proof, --cadical and --timeout require --paths")
    if options.safety and not options.image:
        parser.error("--safety requires --image")
    if options.controls:
        if options.mutations:
            parser.error("--mutations requires --image")
        if options.controls == "all":
            print(json.dumps([json.loads(exercise(suite)) for suite in suites]))
        else:
            print(exercise(options.controls))
    else:
        observe = audit_access if options.safety else audit
        print(json.dumps(observe(options.image, options.mutations), indent=2))
