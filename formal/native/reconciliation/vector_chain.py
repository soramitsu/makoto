"""Single-run Unicorn checks of grouped Rust calls with full-width amounts.

Each invocation starts in the measured vtable thunk. The actual closure,
adapter, grouped batch and scalar suffix run without host intervention.
Observe every batch ledger and the final Rust tuple, or stop at the first
assert_failed entry before executing any assertion code. The four inputs
exercise carries and refusals. This is a finite check, not a timing run.
"""
import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, closure_emulator as ce, path_evidence, vector_caller as vc
else:
    import arm
    import closure_emulator as ce
    import path_evidence
    import vector_caller as vc

require, uc, regs, X = ce.require, ce.uc, ce.regs, ce.X
CASES = {"success": None, "first": 0, "after_full": ce.WIDTH, "last": ce.ROWS-1}
PINS = {
    "a53af1f7dcca9294ccf170d4cde4f04846d297b90104b02cc95ebbcde16d3a4f",
    "217c1092f895f54c8d8ff79fd05fb857100483fa3fef1d2b1d623051bcd3a0e7",
}
THUNK = vc.BASE+vc.THUNK
TOP = ce.SP+32
GROUP_SP = ce.BATCH_SP-448
TAIL_SP = GROUP_SP-640
PRIVATE = GROUP_SP+176


@dataclass(frozen=True)
class Link:
    digest: str
    caller: ce.caller.Caller
    thunk: bytes
    batch: bytes
    scalar: int
    tail: bytes


def extract(image: Path, kind="chain"):
    require(kind == "chain", "expected grouped chain")
    data = path_evidence.read_regular(image, 0x100000, "invalid chain")
    digest = sha256(data).hexdigest()
    require(digest in PINS, "unrecognized grouped image")
    with TemporaryDirectory(prefix="chain-fixture-") as tmp:
        p = Path(tmp) / "measure"
        p.write_bytes(data)
        linked = arm.Image(p)
        batch = arm.linked(p)
    require(vc._bind(linked, batch) == 1088, "wrong grouped frame")
    vc._canonical(data)
    vc._constants(linked)
    scalar, tail = linked.symbol("_mk_fn7")
    _, thunk = linked.function(THUNK)
    _, closure = linked.function(vc.BASE+vc.CLOSURE)
    _, bridge = linked.function(vc.BASE+vc.ADAPTER)
    caller = ce.caller.Caller(vc.BASE+vc.CLOSURE, vc.BASE+vc.ADAPTER, vc.BASE+vc.BATCH,
                              vc.BASE+vc.PANIC, closure, bridge)
    return Link(digest, caller, thunk, batch, scalar, tail)


class Replay(ce.Replay):
    def __init__(self, link, refuse):
        super().__init__(link.caller, link.batch, refuse)
        cpu = self.cpu
        # Keep the original closure-relative fixture addresses. Its caller
        # owns the 32 bytes immediately above the closure entry SP.
        cpu.mem_map(ce.SP, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        cpu.reg_write(regs.UC_ARM64_REG_SP, TOP)
        for base, raw in ((THUNK, link.thunk), (link.scalar, link.tail)):
            for page in range(base-base % ce.PAGE, base+len(raw), ce.PAGE):
                if not any(lo <= page <= hi for lo, hi, _ in cpu.mem_regions()):
                    cpu.mem_map(page, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
            cpu.mem_write(base, raw)
        self.phase = "thunk"
        self.thunk_path = []
        self.groups = self.tails = self.tail_frames = 0
        self.private_writes = []
        self.records = []
        for start, stop, fn in ((THUNK, THUNK+36, self.thunk),
                                (self.image.batch+83*4, self.image.batch+83*4, self.group),
                                (link.scalar, link.scalar, self.suffix),
                                (link.scalar+11*4, link.scalar+11*4, self.tail_frame),
                                (self.image.batch+412*4, self.image.batch+412*4, self.returned)):
            self.hooks.append(cpu.hook_add(uc.UC_HOOK_CODE, fn, begin=start, end=stop))

    def write(self, cpu, access, addr, size, value, user):
        end = addr+size
        if self.phase == "thunk":
            require(ce.SP+8 <= addr and end <= TOP, "out of thunk store")
        elif self.phase == "scalar":
            if PRIVATE <= addr and end <= PRIVATE+96:
                self.private_writes.extend(range(addr, end))
            else:
                require(TAIL_SP <= addr and end <= GROUP_SP, "out of suffix store")
        elif self.phase == "batch" and GROUP_SP <= addr and end <= ce.BATCH_SP:
            return
        elif self.phase == "batch" and not (ce.LEDGER <= addr and end <= ce.LEDGER+96):
            raise ValueError("out of grouped store")
        else:
            super().write(cpu, access, addr, size, value, user)

    def thunk(self, cpu, addr, size, _):
        pc = (addr-THUNK)//4
        self.thunk_path.append(pc)
        if pc == 7:
            require(self.phase == "closure" and self.sp() == ce.SP and
                    self.saved() == self.at_closure, "closure return ABI")
            self.phase = "thunk"
        require(self.phase == "thunk", "unexpected thunk execution")

    def closure(self, cpu, addr, size, user):
        if addr == self.image.first:
            require(self.phase == "thunk" and self.sp() == ce.SP and
                    cpu.reg_read(X[0]) == ce.SP+8 and cpu.mem_read(ce.SP+8, 8) == ce.pack(ce.HEADER)
                    and cpu.reg_read(X[8]) == ce.RESULT and cpu.reg_read(X[30]) == THUNK+28,
                    "closure entry ABI")
            self.at_closure = self.saved()
            self.phase = "closure"
        super().closure(cpu, addr, size, user)

    def frame(self, cpu, addr, size, _):
        require(self.phase == "batch" and self.sp() == GROUP_SP, "grouped SP")
        self.frames += 1
        self.group_count = 0

    def group(self, cpu, addr, size, _):
        row = self.expected[self.calls]
        i = 256*self.group_count
        require(self.phase == "batch" and self.sp() == GROUP_SP and i+256 <= row.hi-row.lo and
                [cpu.reg_read(X[n]) for n in (22, 24, 17)] == [i, 8*i, i+256], "group cursor")
        self.group_count += 1
        self.groups += 1

    def suffix(self, cpu, addr, size, _):
        row = self.expected[self.calls]
        prefix = 256*(row.accepted//256)
        left = row.hi-row.lo-prefix
        read = cpu.reg_read
        require(self.phase == "batch" and self.sp() == GROUP_SP and read(X[0]) == PRIVATE
                and read(X[22]) == prefix and read(X[30]) == self.image.batch+412*4,
                "suffix link or prefix")
        require(self.group_count == prefix//256 + int(left >= 256) and left > 0, "group count")
        for j, width in enumerate(ce.STRIDE):
            if 1 <= j <= 3:
                address, count = read(X[2*j]), read(X[2*j+1])
            else:
                at = 160 if j == 0 else 16*(j-4)
                address, count = struct.unpack("<QQ", cpu.mem_read(GROUP_SP+at, 16))
                if j == 0:
                    require(read(X[1]) == GROUP_SP+at, "suffix first descriptor")
            require((address, count) == (ce.BASES[j]+(row.lo+prefix)*width, left),
                    "suffix descriptor")
        self.tails += 1
        self.phase = "scalar"
        self.suffix_saved = self.saved()
        self.private_writes.clear()

    def tail_frame(self, cpu, addr, size, _):
        require(self.phase == "scalar" and self.sp() == TAIL_SP, "suffix SP")
        self.depth = TOP-self.sp()
        self.tail_frames += 1

    def returned(self, cpu, addr, size, _):
        row = self.expected[self.calls]
        require(self.phase == "scalar" and self.sp() == GROUP_SP and self.saved() == self.suffix_saved,
                "suffix return ABI")
        require((cpu.reg_read(X[0]), cpu.reg_read(X[1]) & 255) == (row.accepted % 256, row.code),
                "suffix return pair")
        require(self.private_writes == list(range(PRIVATE, PRIVATE+96)), "private ledger stores")
        require(cpu.mem_read(PRIVATE, 96) == row.ledger, "private ledger bytes")
        self.phase = "batch"


    def adapter(self, cpu, addr, size, user):
        if addr != self.image.adapter+72*4:
            return super().adapter(cpu, addr, size, user)
        require(self.phase == "batch" and self.sp() == ce.BATCH_SP and self.saved() == self.batch_saved,
                "grouped return ABI")
        self.check_pair("batch")
        require(self.ledger_writes == ce.addresses(ce.LEDGER, (32, 64, 0), 32), "grouped ledger stores")
        raw = bytes(cpu.mem_read(ce.LEDGER, 96))
        row = self.expected[self.calls]
        require(raw == row.ledger, "grouped ledger bytes")
        self.records.append(dict(lo=row.lo, hi=row.hi, groups=self.group_count,
                                 accepted=cpu.reg_read(X[0]), code=cpu.reg_read(X[1]) & 255,
                                 ledger=list(struct.unpack("<12Q", raw))))
        self.ledger_writes.clear()
        self.phase = "adapter"
        self.adapter_path.append(72)

    def run(self):
        cpu = self.cpu
        cpu.emu_start(THUNK, ce.RETURN, timeout=180_000_000)
        row = self.expected[-1]
        stop = self.image.panic if row.code else ce.RETURN
        require(cpu.reg_read(regs.UC_ARM64_REG_PC) == stop, "wrong stop or emulator timeout")
        require(self.calls == self.frames == self.tails == self.tail_frames == len(self.expected)
                == len(self.records) and self.depth == 1456, "missing calls or incorrect stack")
        require(not self.ledger_writes and cpu.mem_read(ce.LEDGER, 96) == row.ledger,
                "unexpected late ledger change")
        raw = bytes(cpu.mem_read(ce.RESULT, 96))
        if row.code:
            branch = ce.caller.SITES[self.calls-1] + (6 if self.calls <= 2 else 7)
            require(self.phase == "closure" and self.thunk_path == list(range(7)) and
                    self.closure_path == [*range(branch+1), 278, 279, 280], "unexpected refusal path")
            require(not self.output_writes and raw == ce.POISON, "published refused tuple")
        else:
            require(self.phase == "thunk" and self.thunk_path == list(range(10)) and
                    self.closure_path == list(range(278)), "unexpected success path")
            require(self.sp() == TOP and self.saved() == self.incoming, "thunk return ABI")
            require(self.output_writes == ce.addresses(ce.RESULT, (0, 16, 32, 64, 48, 80), 16),
                    "tuple stores")
            require(raw == row.result, "tuple bytes")
            require(all(self.records[-1]["ledger"][k] for k in (1, 3, 5, 8, 10)),
                    "missing wide carries")
        accepted = sum(n for n, _ in self.observed)
        require(accepted == row.lo+row.accepted, "wrong accepted prefix")
        return dict(calls=self.calls, accepted=accepted, code=self.observed[-1][1],
                    exit="assert_failed" if row.code else "return", stack=self.depth,
                    ledger=sha256(cpu.mem_read(ce.LEDGER, 96)).hexdigest(),
                    result=None if row.code else sha256(raw).hexdigest(),
                    tuple_words=None if row.code else list(struct.unpack("<12Q", raw)),
                    groups=self.groups, suffix_calls=self.tails, observations=self.records)


def replay(link, refuse=None):
    run = Replay(link, refuse)
    try:
        return run.run()
    finally:
        for hook in run.hooks:
            run.cpu.hook_del(hook)



def controls(link):
    """Mutate one machine word after pinning. Check the observed failure."""
    nop = 0xd503201f
    edits = (
        ("thunk", 5, 0x910023e0, 0x910043e0, 0, "closure entry ABI"),
        ("closure", 18, 0x529fffe3, 0x529fffc3, 0, "wrong closure range or pointers"),
        ("closure", 25, 0x54001fa1, nop, 0, "unexpected refusal path"),
        ("bridge", 63, 0xf90003e8, 0xf90003e0, 0, "wrong descriptor pointer"),
        ("batch", 277, 0x54000b61, nop, 0, "suffix link or prefix"),
        ("batch", 420, 0xad000660, nop, 0, "grouped ledger stores"),
        ("tail", 1418, 0xa900276a, nop, 0, "private ledger stores"),
        ("tail", 1510, 0xf9002f66, 0xf9002f7f, ce.WIDTH, "private ledger bytes"),
    )
    rejected = {}
    for name, pc, before, after, refuse, reason in edits:
        parent = link.caller if name in ("closure", "bridge") else link
        raw = bytearray(getattr(parent, name))
        require(struct.unpack_from("<I", raw, pc*4)[0] == before, "stale control")
        struct.pack_into("<I", raw, pc*4, after)
        changed = replace(parent, **{name: bytes(raw)})
        if parent is link.caller:
            changed = replace(link, caller=changed)
        try:
            replay(changed, refuse)
        except ValueError as exc:
            require(str(exc) == reason, f"unrelated {name}[{pc}] rejection: {exc}")
            rejected[f"{name}[{pc}]"] = reason
        else:
            raise ValueError(f"accepted {name}[{pc}] edit")
    return rejected


def audit(image, kind, *, mutations=False):
    link = extract(image, kind)
    cases = {name: replay(link, stop) for name, stop in CASES.items()}
    return dict(kind=kind, image_sha256=link.digest, batch_sha256=sha256(link.batch).hexdigest(),
                scalar_sha256=sha256(link.tail).hexdigest(), unicorn=uc.__version__, rows=ce.ROWS,
                ledger_fields=arm.FIELDS, tuple_fields=vc.driver.RESULT, cases=cases,
                rejected=controls(link) if mutations else {})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=["chain"], default="chain")
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

