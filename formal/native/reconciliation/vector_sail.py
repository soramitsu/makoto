#!/usr/bin/env python3
"""Run linked A64 trials on the upstream Armv9.4-A Sail-generated C machine."""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import vector_isa, qualify_collected, vector_segments
else:
    import vector_isa
    import qualify_collected
    import vector_segments

from core_binding import read_regular as read

check = vector_isa.check
HERE = Path(__file__).resolve().parent
SNAPSHOT = "44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e"
MODEL = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
RUNTIME = "8217b279ef55b3c32e792b9683a75f2ce0cfad29"
LIB = {
    "elf.c": "686c15735203838b732729431df80f6a8cdec253be88611c7a7728ef006a55c4",
    "elf.h": "d133974d920ce644dcb6e780672ea656faaa664f640f58e77fe7a45c089bba55",
    "rts.c": "ecdfcbfcf674f5c85af4b16e08beb9764af8e1304876e9c958def296ed7bd73c",
    "rts.h": "66f46afd28eb07b2d66596e728e3309e6c1cc561237ce017db3218d225f5c3f8",
    "sail.c": "546a00028b7218bc2ce257f9d90472b7176f6463c72649e4b7295044704a8f17",
    "sail.h": "db38a93d5ddf9517fe03e8c2772288cf51ff856988b2f64f9326a667cf7e0615",
    "sail_failure.c": "bc74d349fa1d29fa218b52202b18fb71ae61127d656d507bd811fa6c2c42bc2e",
    "sail_failure.h": "1169c3b9826ecb8c46f5d8eec2ce7c13a75dfe56d4ce3c5d764e98a8c27d84d8",
}
X = [f"x{i}" for i in range(31)]
Q = [f"q{i}" for i in range(32)]
SCALAR = X+["sp", "nzcv"]
REGS = set(SCALAR+Q+["pc"])


def header(src):
    """Keep this adapter usable by the isolated runtime replay."""
    from core_binding import run_checker
    return run_checker("reconciliation/sail_snapshot", ["header"], [src]).decode()


def _stage(mode, source, target, error=None):
    from core_binding import checker_path
    tool = checker_path("reconciliation/sail_snapshot")
    process = subprocess.run([tool, mode, source, target], capture_output=True)
    check(process.returncode == 0, error or process.stderr.decode().strip() or "bad Sail input")


def _unpack(snapshot, work):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        _stage("snapshot", snapshot, folder, "wrong Arm emulator snapshot")
        with (folder/"model").open("xb") as stream:
            subprocess.run(["gzip", "-dc", folder/"armv9.c.gz"], stdout=stream, check=True)
        _stage("model", folder/"model", work, "wrong Arm model")


def model(snapshot):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        _unpack(snapshot, folder)
        return (folder/"armv9.c").read_bytes()


def boundaries(src):
    from core_binding import run_checker
    rows = run_checker("reconciliation/hidden_sources", ["index"], [src])
    return {name.encode(): (start, end) for name, start, end in json.loads(rows)}


def prepare(snapshot, runtime, work):
    _unpack(snapshot, work)
    _stage("runtime", runtime, work)
    (work/"vector_sail.c").write_bytes(read(HERE/"vector_sail.c", 1 << 20, "invalid Sail adapter"))


def build(work, gmp, *, trace=False, continuous=False):
    flags = ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG"]
    subprocess.run(flags+["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=work, check=True)
    prog = work/"sail-steps"
    if trace or continuous:
        flags.append("-DMAKOTO_SAIL_TRACE")
    if continuous:
        flags.append("-DMAKOTO_SAIL_CONTINUOUS")
    subprocess.run(flags+["-O2", "-o", str(prog), "vector_sail.c", "armv9.o",
                          *(k for k in LIB if k.endswith(".c")), "-L", str(gmp.resolve()/"lib"),
                          "-lgmp", "-lz"], cwd=work, check=True)
    return prog


def pack(*nums):
    return struct.pack(f"<{len(nums)}Q", *nums)


class Machine:
    def __init__(self, process):
        self.p = process

    def run(self, pc, stop, limit, regs, memory, reads):
        check(pc and regs.keys() <= REGS and regs.get("pc", pc) == pc and
              not regs.get("nzcv", 0) & ~0xf0000000, "invalid Sail register inputs")
        values = pack(*(regs.get(k, 0) for k in SCALAR))
        vectors = b"".join(regs.get(k, 0).to_bytes(16, "little") for k in Q)
        spans = [(a, len(b)) for a, b in memory]+list(reads)
        msg = [pack(pc, stop, limit, len(memory), len(reads)), values, vectors,
               *(pack(a, n) for a, n in spans), *(b for a, b in memory)]
        self.p.stdin.write(b"".join(msg))
        self.p.stdin.flush()

        def receive(n):
            data = self.p.stdout.read(n)
            check(len(data) == n, f"Sail stopped at entry {pc:#x}")
            return data

        marker, count, result_pc = struct.unpack("<3Q", receive(24))
        check(marker == 0x5341494c and count <= limit, "invalid Sail response")
        result = dict(zip(SCALAR, struct.unpack("<33Q", receive(33*8)), strict=True))
        result.update((k, int.from_bytes(receive(16), "little")) for k in Q)
        result["pc"] = result_pc
        return count, result, [receive(n) for _, n in reads]


@contextmanager
def running(prog):
    with subprocess.Popen([prog], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            yield Machine(proc)
            proc.stdin.write(pack(0))
            proc.stdin.flush()
            check(proc.wait(timeout=90) == 0 and not proc.stdout.read(), "Sail shutdown")
        finally:
            if proc.poll() is None:
                proc.kill()


def inputs(evidence, kind):
    """The second timed build must have the same extracted functions."""
    versions = []
    for index, suffix in enumerate(("", "-rebuild")):
        path = evidence/("niuepay-vector"+suffix)/kind/"measure"
        data = read(path, 1 << 20, "invalid measured link")
        with TemporaryDirectory() as tmp:
            frozen = Path(tmp)/"measure"
            frozen.write_bytes(data)
            digest, bodies = vector_isa.regions(frozen, kind)
        check(digest == qualify_collected.IMAGES[index][kind], "wrong Sail trial link")
        versions.append((digest, bodies, data))
    check(versions[0][1] == versions[1][1], "different batch or fallback on rebuild")
    if kind == "chain":
        # Compare every extra caller word and PC, including the failure edges.
        if __package__:
            from . import vector_caller_isa
        else:
            import vector_caller_isa

        def calls(raw):
            return {k: [(e.ins.address, bytes(e.ins.bytes)) for e in ops]
                    for k, ops in vector_caller_isa.decode(raw).items()}

        check(calls(versions[0][2]) == calls(versions[1][2]), "different caller on rebuild")
    return [x[0] for x in versions], versions[0][1], versions[0][2]


def refusal(machine, data, old):
    """Fetch the real thunk through failure and stop at the first outgoing call.

    Start in a fresh emulator. The first row has invalid kind and zero
    amounts. Only the first group and selector sample are needed. Put the
    relocated __DATA at the start of the writable block at 5 GiB.
    """
    ce, caller = vector_segments.ce, vector_segments.caller
    base = (5 << 30)-0x60000
    slot, counter = base+0x60c00, base+0x60cd0
    sp, ledger = vector_segments.SP, vector_segments.LEDGER
    high = old >> 63
    stop = base+0x445c0 if high else vector_segments.TLS
    frame = dict(x0=ce.CAPTURE, x8=ce.RESULT, x30=ce.RETURN, sp=sp, x18=0x12345678)
    image = bytearray(data)
    struct.pack_into("<Q", image, counter-base, old)
    struct.pack_into("<Q", image, slot-base, vector_segments.TLS)
    desc = b"".join(pack(ce.ROWS, p, ce.ROWS) for p in ce.BASES)
    memory = [(base, bytes(image)), (sp-1456, bytes([0xa5])*1456),
              (ce.RESULT, ce.POISON), (ce.CAPTURE, pack(ce.HEADER)), (ce.HEADER, desc)]
    for j, (origin, stride) in enumerate(zip(ce.BASES, ce.STRIDE, strict=True)):
        first = bytes([255]) if j == 0 else bytes(stride)
        memory.append((origin, first+bytes(256*stride)))
    final = (old+1) & ce.MASK
    struct.pack_into("<Q", image, counter-base, final)
    expected = [(base, bytes(image)), (ledger, bytes(96)), *memory[2:]]
    steps, result, observed = machine.run(base+caller.THUNK, stop, 16000, frame, memory,
                                          [(p, len(b)) for p, b in expected])
    check(0 < steps < 16000 and result["pc"] == stop and result["x18"] == frame["x18"]
          and result["sp"] == sp-816 and result["x30"] == base+(0x21934 if high else 0x214ec),
          "wrong Sail assertion handoff")
    check(observed == [b for p, b in expected], "wrong Sail refusal memory")
    args = (dict(x1=base+caller._move(0x5197d)) if high else
            dict(x0=slot, x8=sp-208-368, x19=1, x23=0))
    check(all(result[k] == value for k, value in args.items()), "wrong Sail assertion arguments")
    return dict(initial=old, final=final, steps=steps, base=hex(base), stop=hex(stop))


def relay(machine, command):
    """Relay framed requests. The checker reads directly from the emulator pipe."""
    with subprocess.Popen(command, stdin=machine.p.stdout, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as driver:
        try:
            while True:
                line = driver.stdout.readline(16)
                if not line:
                    raise ValueError(driver.stderr.read().decode().strip() or "incomplete Sail replay")
                n = int(line)
                if n == 0:
                    break
                check(0 < n <= 1 << 22, "invalid Sail message size")
                request = driver.stdout.read(n)
                check(len(request) == n and driver.stdout.read(1) == b"\n", "short Sail message")
                machine.p.stdin.write(request)
                machine.p.stdin.flush()
            report = driver.stdout.read()
            check(driver.wait() == 0 and not driver.stderr.read(), "failed Sail replay")
            return json.loads(report)
        finally:
            if driver.poll() is None:
                driver.kill()


def individual(machine, effects, extended, probe=None):
    from core_binding import checker_path
    binary = checker_path("reconciliation/instruction_trials")
    with TemporaryDirectory() as tmp:
        meta, oracle = Path(tmp)/"program", Path(tmp)/"effects"

        def plan(data):
            meta.write_bytes(data)
            result = subprocess.run([binary, "plan", meta], capture_output=True)
            check(result.returncode == 0, result.stderr.decode().strip() or "invalid instruction plan")
            return result.stdout

        family = 2 if probe else int(extended)
        records = vector_isa.sail_effects(effects, family, plan)
        oracle.write_bytes(records)
        command = [binary, "steps", meta, oracle]
        if probe is None:
            return relay(machine, command)
        key, bit = probe
        expected = bytearray(subprocess.check_output([binary, "probe", meta, oracle]))
        offset = 272 + 16*Q.index(key)
        low = not any(expected[offset+8:offset+16])
        expected[offset + bit//8] |= 1 << (bit % 8)
        result = subprocess.run(command, input=pack(0x5341494c, 1) + expected, capture_output=True)
        check(result.returncode == 1, "accepted changed vector register")
        return [low, result.stderr.decode().strip()]


def batches(machine, bodies, extended):
    """Forward length-delimited requests and let the checker read Sail's stdout directly."""
    from core_binding import checker_path
    check(set(bodies) == {"batch", "scalar"}, "missing grouped code")
    code = bytearray()
    for key, words in (("batch", 422), ("scalar", 1527)):
        pc, raw = bodies[key]
        check(len(raw) == 4*words, f"unexpected {key} extent")
        code.extend(pack(pc) + raw)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "code"
        path.write_bytes(code)
        mode = "all-batches" if extended else "batches"
        command = [checker_path("reconciliation/vector_trials"), mode, path]
        return relay(machine, command)


def run_link(prog, evidence, kind, *, extended_steps=False, extended_batches=False):
    digests, bodies, data = inputs(evidence, kind)
    report = dict(images=digests)
    with running(prog) as machine:
        effects = vector_isa.decode(bodies)
        check({name: len(ops) for name, ops in effects.items()} == dict(batch=422, scalar=1527),
              "incomplete grouped code")
        report["individual"] = individual(machine, effects, extended_steps)
        if kind == "chain":
            if __package__:
                from . import vector_caller, vector_caller_isa
            else:
                import vector_caller
                import vector_caller_isa
            vector_caller._canonical(data)
            caller = individual(machine, vector_caller_isa.decode(data), extended_steps)
            check(caller["words"] == 479, "missing linked caller")
            report["caller"] = caller
    # A clean emulator for the full executions, including freshly seeded data.
    with running(prog) as machine:
        report["batches"] = batches(machine, bodies, extended_batches)
    if kind == "chain":
        for name, old in (("resolver", 0), ("diagnostic", (1 << 64)-1)):
            with running(prog) as machine:
                report[name] = refusal(machine, data, old)
    return report


RESULTS = "reconciliation/sail_results"


def summary(reports):
    from core_binding import encoded, run_checker
    counts = json.loads(run_checker(RESULTS, ["summary"], [encoded(reports)]))
    return dict(counts, links=reports)


def observe(action, *args):
    """Exercise the independent stream transport and local instruction models."""
    from io import BytesIO
    from types import SimpleNamespace
    from core_binding import run_checker

    if action == "snapshot":
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            path = folder / "snapshot"
            path.write_bytes(b"wrong")
            try:
                prepare(path, folder, folder)
            except ValueError as error:
                return [str(error), (folder / "armv9.c").exists()]
    if action == "packet":
        pc, data, reply, before = args
        proc = SimpleNamespace(stdin=BytesIO(), stdout=BytesIO(bytes.fromhex(reply)))
        n, after, output = Machine(proc).run(pc, 0, 1, before, [(data, b"xyz")], [(data, 3)])
        payload, = output
        return [n, after["pc"], {k: after[k] for k in before}, payload.hex(),
                sha256(proc.stdin.getvalue()).hexdigest()]
    if action == "reply":
        proc = SimpleNamespace(stdin=BytesIO(), stdout=BytesIO(pack(*args[0])))
        return Machine(proc).run(4, 0, 1, {}, [], [])
    if action == "register":
        return Machine(None).run(4, 0, 1, args[0], [], [])
    if action == "upper":
        code, key, bit = args
        effects = vector_isa.decode({"BSL": (1 << 32, bytes.fromhex(code))})
        return individual(None, effects, False, (key, bit))
    if action == "cases":
        return json.loads(vector_isa.arm.run_checker("reconciliation/vector_trials", ["labels"], []))
    if action == "stops":
        uc, regs = vector_segments.uc, vector_segments.regs
        cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
        cpu.mem_map(0x1000, 4096)
        cpu.mem_write(0x1000, bytes.fromhex("00040091 ffffff17"))

        def step(start, stop, limit):
            cpu.ctl_flush_tb()
            cpu.emu_start(start, stop, count=limit)
            run_checker("reconciliation/retail_link", ["stop"], [pack(cpu.reg_read(regs["pc"]), stop)])

        values = []
        for _ in range(args[0]):
            step(0x1000, 0x1004, 8)
            values.append(cpu.reg_read(regs["x0"]))
            step(0x1004, 0x1000, 8)
        try:
            step(0x1000, args[1], args[2])
        except ValueError as error:
            return [values, str(error)]
    if action == "boundary":
        key, = args
        state = dict.fromkeys(vector_segments.regs, 0)
        other = state if key in (None, "memory") else dict(state, **{key: 1})
        run_checker("reconciliation/retail_link", ["boundary"],
                    [vector_segments.bank(state), vector_segments.bank(other),
                     b"abc", b"abd" if key == "memory" else b"abc"])
        return None
    raise ValueError("unknown Sail observation")


def exercise():
    from core_binding import encoded, run_checker
    rows = []
    for request in json.loads(run_checker(RESULTS, ["requests"], [])):
        try:
            rows.append(observe(*request))
        except ValueError as error:
            rows.append(str(error))
    return run_checker(RESULTS, ["check"], [encoded(rows)]).decode()


def retail_run(prog, evidence):
    digests, _, data = inputs(evidence, "chain")
    with TemporaryDirectory() as tmp:
        image = Path(tmp) / "chain"
        image.write_bytes(data)
        result = vector_segments.replay(image, prog)
    check(result["image_sha256"] == digests[0] and result["batch_calls"] == 16 and
          len(result["boundaries"]) == 17 and result["column_bytes"] == 50_000_000,
          "incomplete retail boundary checks")
    return result


def qualify(evidence, snapshot, runtime, gmp, extended_steps=False, extended_batches=False,
            retail=False):
    check(sys.byteorder == "little", "little endian machine required")
    with TemporaryDirectory(prefix="sail-arm-") as tmp:
        work = Path(tmp)
        prepare(snapshot, runtime, work)
        prog = build(work, gmp)
        reports = {kind: run_link(prog, evidence, kind, extended_steps=extended_steps,
                                  extended_batches=extended_batches)
                   for kind in ("chain", "slices")}
        result = summary(reports)
        if retail:
            result["mixed_retail"] = retail_run(prog, evidence)
        return result


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        print(exercise())
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("snapshot", "runtime", "gmp", "evidence"):
        parser.add_argument("--"+key, type=Path, required=True)
    parser.add_argument("--extended-steps", action="store_true", help="16 trials per instruction")
    parser.add_argument("--extended-batches", action="store_true", help="include all 246 batch trials")
    parser.add_argument("--retail", action="store_true", help="compare both callers with Unicorn batches")
    print(json.dumps(qualify(**vars(parser.parse_args())), indent=2, sort_keys=True))
