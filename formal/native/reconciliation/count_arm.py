"""Generate a Lean decoder check and candidate trees for count-first ARM64."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import struct
import subprocess

if __package__:
    from . import arm, execution, grouped_arm, grouped_iteration, pay_arm, room_iteration
else:
    import arm
    import execution
    import grouped_arm
    import grouped_iteration
    import pay_arm
    import room_iteration

HERE = Path(__file__).resolve().parent
COUNT = 299
BODY = "1e3ec42918302897c0de240cc068e0180907b79e66deb7f875d41d879dc0fee9"


class Fast(grouped_iteration.Fast):
    count = COUNT
    head = 66
    data = (1, 21, 22, 23, 24, 5, 3, 30)
    caller = 0

    def __init__(self):
        pay_arm.PayState.__init__(self, False)
        self.reg.update({8: "i", 19: "n.kind"})
        if self.caller == "spill0":
            self.stack[0] = self.reg.pop(0)

    def more(self):
        arm.require(self.frame and not self.out and
                    all(self.stack.get(k) == v for k, v in self.saved.items()), "changed frame")
        arm.require(self.slot(self.caller) == ("totals", 0) and self.get(19) == "n.kind"
                    and all(self.slot(r) == ("data", j) for j, r in enumerate(self.data)),
                    "bad backedge pointers")
        totals = arm.record(self.slot(r) for r in self.live)
        return f"(.more {arm.word(self.get(8))} {totals})"


class Slow(Fast):
    head = 120
    data = (*Fast.data[:7], "spill24")
    caller = "spill0"


def execute(state, w, pc):
    if w == 0xeb1a032e:  # SUBS x14,x25,x26
        x, y = arm.word(state.get(25)), arm.word(state.get(26))
        state.flags = {"hs": f"{y} ≤ {x}"}
        state.put(14, f"({x} - {y})")
    elif w == 0xfa5b21c0:  # CCMP x14,x27,#0,hs
        x, y = arm.word(state.get(14)), arm.word(state.get(27))
        state.flags = {"eq": f"{state.flags['hs']} ∧ {x} = {y}"}
    elif w == 0x710011df:  # CMP w14,#4
        state.flags = {"eq": f"{arm.byte(state.get(14))} = 4"}
    else:
        return grouped_iteration.execute(state, w, pc)
    return pc + 1


def lift(raw):
    words = struct.unpack("<299I", raw)
    fast, a, af = room_iteration.walk(words, Fast, execute)
    slow, b, bs = room_iteration.walk(words, Slow, execute)
    sites = a | b
    arm.require(sites | set(range(66)) | set(range(116, 120)) | set(range(203, 206))
                == set(range(COUNT)), "unclassified instruction")
    return fast, slow, {"fast": af, "slow": bs, "loop_sites": len(sites)}


def operation(text, word, base, count):
    if m := re.fullmatch(r"ccmp\s+x(\d+),\s*x(\d+),\s*#(?:0|0x0),\s*hs", text):
        return f".ccmpHs {int(m[1])} {int(m[2])}"
    return grouped_arm.operation(text, word, base, count)


def term(op):
    return op if op.startswith(".ccmpHs ") else ".old (" + grouped_arm.term(op) + ")"


def listing(image, out, objdump=None, *, saved=None):
    binary = arm.Image(image)
    base, raw = binary.symbol(arm.SYMBOL)
    arm.require(raw == arm.linked(image) and sha256(raw).hexdigest() == BODY, "different count body")
    if saved is not None:
        text = saved.read_text(encoding="utf-8")
        ops = grouped_arm.parse_listing(text, base, raw, count=COUNT, parse=operation)
        (out / "count-llvm.txt").write_text(text, encoding="utf-8")
        return raw, ops
    if not objdump:
        objdump = shutil.which("llvm-objdump") or subprocess.check_output(
            ["xcrun", "--find", "llvm-objdump"], text=True).strip()
    ops = grouped_arm.disassemble(objdump, binary.data, base, raw, out / "count-llvm.txt",
                                  count=COUNT, parse=operation)
    return raw, ops


def controls(words):
    faults = [
        ("fastRead", 66, 0, "true one 0 zero maint"),
        ("fastKind", 67, 0, "true one 0 zero maint"),
        ("slowRead", 120, 0, "false one 0 zero maint"),
        ("slowFlags", 125, 0, "false one 0 zero maint"),
        ("spill", 143, 0, "false one 0 zero maint"),
        ("recover", 283, 0, "false one 0 zero pay"),
        ("write", 284, 0, "true one 0 zero maint"),
        ("frame", 297, 0, "false one 0 zero pay"),
    ]
    accepted = ".ret ⟨{ zero with m := 1, sl := 1, wl := 1 }, 1, 0⟩"
    rejected = ".ret ⟨zero, 0, 1⟩"
    changes = [
        ("wrongDifference", 97, words[97] ^ (1 << 16), "true one 0 zero maint",
         accepted, rejected),
        ("wrongCondition", 97, 0xfa5b91c0, "true one 0 zero maint", accepted, rejected),
        ("wrappedBorrow", 97, 0xfa5b91c0, "true one 0 zero ⟨0,0,top,1,0,0,0,4⟩",
         rejected, ".ret ⟨{ zero with m := 1, cl := top, wl := 1 }, 1, 0⟩"),
        ("maintenanceCount", 99, words[99] ^ (1 << 24), "true one 0 zero maint",
         accepted, ".ret ⟨zero, 0, 2⟩"),
        ("waived", 108, words[108] ^ (1 << 5), "true one 0 zero maint",
         accepted, ".ret ⟨{ zero with m := 1, sl := 1 }, 1, 0⟩"),
        ("paymentOverflow", 191, words[191] ^ (1 << 24), "false one 0 full pay",
         ".ret ⟨full, 0, 5⟩", ".ret ⟨{ zero with p := 1, ql := 1 }, 1, 0⟩"),
    ]
    return room_iteration.control_examples(words, faults, changes)


def generate(image, out, objdump=None, *, saved=None):
    raw, ops = listing(image, out, objdump, saved=saved)
    fast, slow, report = lift(raw)
    words = struct.unpack("<299I", raw)
    tests, report["controls"] = controls(words)
    template = (HERE / "CountMachine.lean.in").read_text()
    for key, value in {
        "BYTES": ", ".join(map(str, raw)), "WORDS": ", ".join(map(hex, words)),
        "LLVM": ",\n  ".join(map(term, ops)), "FAST": fast, "FAST_RESULT": execution.candidate(fast),
        "SLOW_RESULT": execution.candidate(slow), "CONTROLS": tests,
    }.items():
        arm.require(template.count("@" + key + "@") == 1, "count template " + key)
        template = template.replace("@" + key + "@", value)
    (out / "CountMachine.lean").write_text(template)
    branches = {pc: int(op.split()[-1]) for pc, op in enumerate(ops)
                if op.split()[0] in (".jump", ".bCond", ".higher", ".cbz", ".tbz", ".tbnz")}
    report.update(body_sha256=BODY, instructions=COUNT, destinations={str(i): v for i, v in branches.items()},
                  branches=len(branches), fast_tree_sha256=sha256(fast.encode()).hexdigest(),
                  slow_tree_sha256=sha256(slow.encode()).hexdigest())
    return report
