#!/usr/bin/env python3
"""Check the linked PC equations and both exits of the first shared RMW.

Read the chain as data. The trusted loader supplies the TLV resolver.
No external call is executed. This supplements the sequential ISA replay.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct

import z3 as z

if __package__:
    from . import isa_runtime as rt, isa_sleigh as sl
    from . import arm
else:
    import isa_runtime as rt
    import isa_sleigh as sl
    import arm

import core_binding

BASE, STACK, check = rt.BASE, rt.STACK, rt.check
HERE = Path(__file__).resolve().parent
PC = (*range(rt.STOP, 0x214ec, 4), *range(0x21908, 0x21934, 4))
MASKS = {525: 1, 1009: 1, 55: 3, 35: 4, 18: 6, 630: 1, 90: 1, 617: 2, 68: 1}
KINDS = {"next": 1306, "call": 26, "conditional": 94, "ret": 5, "branch": 24,
         "page": 12, "indirect": 1}
BOUNDARIES = dict(high=0x445c0, low="__tlv_bootstrap", low_lr=0x214ec,
                  high_lr=0x21934, panic_frame=608)
PRINTS = {
    "LinkedMach": ("Mach", ""),
    "LinkedMachImage": ("Mach", ""),
    "Relocated": ("Relocated", "site dispatch serial page move step returnAddress fits "
                  "exactWord oldHighBit wrap"),
    "RelocatedTable": ("Relocated", "count checked selected counter linkedDispatch"),
    "CounterTrace": ("CounterTrace", "linked exits"),
    "HandlerTrace": ("HandlerTrace", "linked aligned handoff exits"),
    "HandlerMemory": ("HandlerMemory", "linked narrow inputs safe checked edge reject"),
    "HandlerClosed": ("HandlerClosed", "linked enter checked reject"),
}


def extra(data):
    return [rt.instruction(data, pc) for pc in PC]


def rows(data, code):
    sizes = dict(closure=281, adapter=77, batch=989, thunk=10, handler=91, counter=20)
    check({k: len(v) for k, v in code.items()} == sizes, "incomplete regions")
    table = {}
    tags = Counter()
    for group in code.values():
        for op in group:
            ins = op.ins
            pc = ins.address - BASE
            check(pc not in table and data[pc:pc+4] == ins.bytes, "duplicate or changed word")
            word = int.from_bytes(ins.bytes, "little")
            tag = {"b": "branch", "bl": "call", "adrp": "page", "ret": "ret",
                   "blr": "indirect"}.get(ins.mnemonic, "next")
            if op.conditional:
                tag = "conditional"
            target = pc+4
            if tag in ("branch", "call", "page", "conditional"):
                target = ins.operands[-1].imm - BASE
            if tag in ("next", "page"):
                rt.equal(op.changes["pc"], BASE+pc+4, "unclassified PC write")
            if tag == "page":
                check(target % 4096 == 0 and 0 <= target < 0x64000, "invalid page")
            else:
                check(target % 4 == 0 and 0x838 <= target < 0x4a158, "outside text")
            tags[tag] += 1
            table[pc] = f"⟨{pc:#x}, {word:#x}, .{tag}, {target:#x}⟩"
    check(len(table) == 1468 and tags == KINDS, "incomplete site list")
    return [table[p] for p in sorted(table)], dict(tags)


def table_source(sites):
    body = ",\n  ".join(sites)
    return f"""import LinkedMach
import LinkedMachImage
import Relocated

namespace NiuePay.Relocated
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def read := Mach.u32 (Mach.unpack Mach.pages)
def sites : List Site := [
  {body}]

theorem count : sites.length = 1468 := by rfl

theorem checked : sites.all (fun s => decide (valid read s)) = true := by rfl

theorem selected (s : Site) (h : s ∈ sites) : valid read s :=
  of_decide_eq_true (List.all_eq_true.mp checked s h)

theorem counter : counterPair read = true ∧ read 0x214c8 = 0xf82a0129 ∧
    read 0x214cc = 0xb7f821e9 := by decide

theorem linkedDispatch (m : Mapping) (v : BitVec 64) :
    nextPC (m.base+0x214cc) (read 0x214cc) (stopped (increment v)) 0 =
      m.base + (if 2^63 ≤ v.toNat then 0x21908 else 0x214d0) := by
  rw [counter.2.2]
  exact dispatch m v

#print axioms count
#print axioms checked
#print axioms selected
#print axioms counter
#print axioms linkedDispatch
end NiuePay.Relocated
""".encode()


def sources_for(data, sites):
    module = core_binding.run_checker("reconciliation/projection", ["image-source"], [data])
    sources = {"LinkedMach": (HERE / "LinkedMach.lean").read_bytes(), "LinkedMachImage": module}
    for name in PRINTS:
        if name not in sources:
            sources[name] = (table_source(sites) if name == "RelocatedTable" else
                             (HERE / (name + ".lean")).read_bytes())
    # Check the order, contents and two generated modules before Lean.
    inventory = [[name, type(raw) is bytes] for name, raw in sources.items()]
    pairs = []
    for name, raw in sources.items():
        if name in PRINTS and name not in ("LinkedMachImage", "RelocatedTable"):
            pairs.extend((raw, (HERE/(name+".lean")).read_bytes()))
    core_binding.run_checker(rt.HANDLER, ["inventory"], [core_binding.encoded(inventory), *pairs])
    _, bodies = rt.cross.image_regions(data)
    core_binding.run_checker("reconciliation/image_fields", ["source"], [
        sources["LinkedMachImage"], data, bodies["closure"], bodies["adapter"], bodies["batch"]])
    core_binding.run_checker(rt.HANDLER, ["table"], [data, sources["RelocatedTable"]])
    return sources


def prove(data, sites, out, lean_bin):
    out.mkdir()
    return arm.prove_projection(sources_for(data, sites), out, lean_bin, prints=PRINTS)


def fields(path, ops):
    raw = core_binding.read_regular(path, 3*1024*1024, "invalid Sail file")
    check(sha256(raw).hexdigest() == rt.cross.SAIL_SHA256, "wrong Sail revision")
    names = {**rt.cross.spellings(), 525: "ldadd", 90: "blr"}
    tags = Counter()
    for (tag,), parts in rt.cross.sail_decode(raw, "counter", ops, names):
        if tag == 525:
            check(parts == dict(Rt=9, Rn=9, opc=0, Rs=10, R=0, A=0, size=3),
                  "unrecognized atomic fields")
        if tag == 90:
            check(parts["Rn"] == 9 and parts["A"] == 0, "unrecognized indirect call")
        tags[tag] += 1
    check(tags == MASKS, "unexpected counter decode")
    return {str(k): v for k, v in tags.items()}


def shared(s, op, address, source, *, atomic=False):
    """Supply a single 64-bit read, checking the full event at the boundary."""
    check(op.inputs.keys() <= s.regs.keys() and set(op.changes) == {"pc", "x9"},
          "shared transfer register set")
    env = [(v, s.regs[key]) for key, v in op.inputs.items()]
    ev = lambda x: rt.mem.evaluate(x, env)
    check([(item.write, item.size) for item in op.memory] ==
          ([(False, 8), (True, 8)] if atomic else [(False, 8)]), "shared event shape")
    for item in op.memory:
        rt.equal(ev(item.address), BASE+address, "shared address")
    env.append((op.memory[0].value, source))
    if atomic:
        rt.equal(ev(op.memory[1].value), source+1, "atomic increment")
    s.regs["x9"] = ev(op.changes["x9"])
    rt.equal(s.regs["x9"], source, "shared result")
    return ev(op.changes["pc"])


def continuation(entry, ops):
    """Follow both possible edges with arbitrary old value and resolver."""
    check(tuple(o.ins.address-BASE for o in ops) == PC, "counter pc sequence")
    old, resolver = z.BitVecs("event_old tlv_bootstrap", 64)
    s = entry.fork(z.BoolVal(True))
    dst = shared(s, ops[0], 0x60cd0, old, atomic=True)
    rt.equal(dst, BASE+PC[1], "atomic next")
    high = z.UGE(old, rt.const(1 << 63))
    dst = rt.step(s, ops[1], -608)
    choice = z.If(high, rt.const(BASE+0x21908), rt.const(BASE+0x214d0))
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=10000)
    solver.add(dst != choice)
    check(solver.check() == z.unsat, "counter dispatch")
    for n in (0, (1 << 63)-1, 1 << 63, (1 << 64)-1):
        rt.equal(z.substitute(dst, (old, rt.const(n))),
                 BASE+(0x21908 if n >> 63 else 0x214d0), "old counter boundary")

    for stop, arm in ((False, ops[2:9]), (True, ops[9:])):
        t = s.fork(high if stop else z.Not(high))
        events = []
        for op in arm:
            pc = op.ins.address-BASE
            if pc == 0x214e4:
                dest = shared(t, op, 0x60c00, resolver)
            else:
                for item in op.memory:
                    env = [(v, t.regs[k]) for k, v in op.inputs.items()]
                    at = rt.mem.offset(rt.mem.evaluate(item.address, env), STACK)
                    events.append((item.write, at, item.size))
                dest = rt.step(t, op, -608)
            if op is not arm[-1]:
                rt.equal(dest, BASE+pc+4, "counter fallthrough")
        rt.equal(t.regs["sp"], STACK-608, "counter SP")
        rt.equal(t.regs["x18"], rt.mem.SAVED["x18"], "platform register")
        rt.equal(t.regs["x30"], arm[-1].ins.address+4, "counter LR")
        offsets = list(range(-560, -528, 8)) if stop else []
        check(events == [(True, at, 8) for at in offsets], "counter stack stores")
        if stop:
            rt.equal(dest, BASE+0x445c0, "diagnostic call")
            rt.equal(t.regs["x1"], BASE+0x5197d, "diagnostic constant")
            for at, value in zip(offsets, (STACK-584, BASE+0x21c30, STACK-600, BASE+0x13b30),
                                 strict=True):
                rt.equal(t.read(at, 8), value, "diagnostic pointer")
        else:
            rt.equal(dest, resolver, "TLV call")
            for reg, value in dict(x0=BASE+0x60c00, x8=STACK-368, x19=1, x23=0).items():
                rt.equal(t.regs[reg], value, "TLV argument")
    return dst != choice


def controls(data, entry, ops, model):
    rejected = {}
    for pc, mask, reason in (
            (0x214c8, 1 << 16, "unknown atomic operation"),
            (0x214cc, 1 << 19, "counter dispatch"),
            (0x214e0, 8 << 10, "shared address"),
            (0x214e8, 1 << 5, "TLV call"),
            (0x21910, 1 << 10, "diagnostic pointer"),
            (0x21930, 1, "diagnostic call")):
        changed = bytearray(data)
        struct.pack_into("<I", changed, pc, struct.unpack_from("<I", data, pc)[0] ^ mask)
        try:
            continuation(entry, extra(bytes(changed)))
        except ValueError as e:
            check(str(e) == reason, f"unexpected rejection {pc:#x}: {e}")
            rejected[hex(pc)] = reason
        else:
            raise ValueError(f"accepted counter edit {pc:#x}")
    # Change the encoded addend on the independent side alone.
    try:
        sl.compare(model, struct.pack("<I", 0xf82b0129), ops[0])
    except sl.Difference:
        rejected["sleigh"] = "different addend"
    else:
        raise ValueError("accepted independent addend edit")
    return rejected



def inspect(data, sail_path, proof, cadical=None, mutations=False):
    if __package__:
        from . import isa_layout as layout
    else:
        import isa_layout as layout

    identity, regions = rt.cross.image_regions(data)
    integrity = json.loads(core_binding.run_checker("reconciliation/image_fields", ["verify"], [data]))
    check(identity == integrity["image_sha256"], "image mismatch")
    code = {k: rt.cross.decode(raw, BASE+rt.cross.REGIONS[k][0]) for k, raw in regions.items()}
    prefix, entry = rt.handler_exit(data)
    handler = rt.handler_report(data, prefix, entry, mutations=mutations)
    ops = extra(data)
    code.update(thunk=rt.thunk(data), handler=prefix, counter=ops)
    sites, tags = rows(data, code)
    masks = fields(sail_path, ops)

    model = sl.Model()
    pending = [continuation(entry, ops)]
    pcode, paths = 0, 0
    for op in ops:
        n, k, helpers = sl.compare(model, bytes(op.ins.bytes), op, pending)
        check(helpers == 0, "unexpected counter helper")
        pcode += n
        paths += k
    check(len(pending) == 21, "missing counter effect")
    cnf = sl.Circuit().dimacs(z.Or(*pending))
    receipt = core_binding.certify(cnf, proof, cadical, 600)
    # Check all bytes of all host objects under the stronger separation
    # contract, independently of the narrower per-instruction footprints.
    spans = [(name, 0, n, name in layout.WRITABLE)
             for name, (n, _) in layout.OBJECTS.items() if name != "image"]
    contract = layout.addresses(spans, shared=True)
    rejected = controls(data, entry, ops, model) if mutations else {}
    return sites, dict(image_sha256=identity, words=len(sites), kinds=tags, layout=contract,
                       handler=handler,
                       batch_sha256=sha256(regions["batch"]).hexdigest(),
                       extension=dict(pcode=pcode, local_paths=paths, words=len(ops),
                                      first_masks=masks, sail=rt.cross.SAIL_SHA256, sla=sl.SLA,
                                      certificate=receipt, rejected=rejected),
                       boundaries=BOUNDARIES.copy())


def audit(image, sail_path, proof, out, lean_bin, cadical=None, mutations=False):
    data = core_binding.read_regular(image, 0x84000, "unknown image")
    sites, result = inspect(data, sail_path, proof, cadical, mutations)
    lean, modules = prove(data, sites, out, lean_bin)
    return dict(result, lean=lean, modules=modules)


class Reader:
    """Exercise the real counter continuation and summary binding."""

    def __init__(self):
        if __package__:
            from . import isa_layout, qualify_collected
        else:
            import isa_layout
            import qualify_collected
        self.layout = isa_layout.Reader()
        self.attach = qualify_collected.attach_relocated
        self.model = sl.Model()

    def observe(self, command, *args):
        if command == "init":
            size, words, sp, x0, x3, x4, x9, x10 = args
            self.data = bytearray(size)
            for pc, word in words:
                struct.pack_into("<I", self.data, pc, word)
            self.ops = extra(bytes(self.data))
            regs = dict(rt.mem.SAVED, sp=STACK + sp, x0=STACK + x0, x3=rt.const(x3),
                        x4=rt.const(x4), x9=rt.const(BASE + x9), x10=rt.const(x10))
            self.entry = rt.mem.State(regs, {}, ())
            return len(self.ops)
        if command == "effects":
            for op in self.ops:
                sl.compare(self.model, bytes(op.ins.bytes), op)
            return
        if command == "continuation":
            length, reverse = args
            ops = self.ops[:length]
            continuation(self.entry, ops[::-1] if reverse else ops)
            return
        if command == "controls":
            return controls(self.data, self.entry, self.ops, self.model)
        if command == "memory":
            return self.entry.memory.copy()
        if command == "register":
            self.entry.regs[args[0]] = rt.const(args[1])
            return
        if command == "instruction":
            struct.pack_into("<I", self.data, args[0], int(args[1], 16))
            return len(extra(bytes(self.data)))
        if command == "addresses":
            return self.layout.observe(command, *args)
        if command == "summary":
            return self.attach(*args[0])["relocated"]["reports"]
        raise ValueError("unknown counter request")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "sail", "proof", "output", "lean-bin"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--cadical", type=Path, help="generate and replay a new counter proof")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    report = audit(args.image, args.sail, args.proof, args.output, args.lean_bin,
                   args.cadical, args.mutations)
    print(json.dumps(report, indent=2, sort_keys=True))
