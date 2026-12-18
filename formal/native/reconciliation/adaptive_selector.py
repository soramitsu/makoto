#!/usr/bin/env python3
"""Check the Core selector against the normalized ARM64 sample in four measured links.

The Core reifier accepts one loop, empty else blocks, a single immutable
slice in slot 0 and no calls. It erases source locations, proof annotations
and local names. Generated Lean contains only fixed syntax and validated
numbers. Each source and machine-code archive is opened as data.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

if __package__:
    from . import adaptive_proof as arm, adaptive_verify as av, count_verify
else:
    import adaptive_proof as arm
    import adaptive_verify as av
    import count_verify

require = arm.require
HERE = Path(__file__).resolve().parent


def fields(node, keys):
    require(type(node) is dict and set(node) == set(keys.split()), f"expected fields {keys}")
    return (node[k] for k in keys.split())


def tag(node):
    require(type(node) is dict and len(node) == 1, "expected a single Core tag")
    return next(iter(node.items()))


def slot(i):
    require(type(i) is int and 0 < i < 17, "unexpected or reserved slot")
    return i


def copy_slot(node):
    (i,) = fields(node, "Copy")
    return slot(i)


def constant(node):
    (value,) = fields(node, "Const")
    (lit,) = fields(value, "Int")
    ty, x = fields(lit, "ty value")
    require(ty == "Usize" and type(x) is str and x == str(int(x)) and 0 <= int(x) < 2**64,
            "usize literal")
    return int(x)


def operand(node):
    if "Copy" in node:
        return f"(.copy {copy_slot(node)})"
    (value,) = fields(node, "Const")
    if "Bool" in value:
        (b,) = fields(value, "Bool")
        require(type(b) is bool, "boolean literal")
        return "(.flag true)" if b else "(.flag false)"
    return f"(.imm {constant(node)})"


def rvalue(node):
    op, v = tag(node)
    if op == "Use":
        return operand(v)
    if op == "Binary":
        lhs, fn, rhs = fields(v, "lhs op rhs")
        require(fn in ("Lt", "Ne", "Ge", "Add"), "unexpected binary operation")
        arg = copy_slot(rhs) if fn == "Ne" else constant(rhs)
        return f"(.{fn.lower()} {copy_slot(lhs)} {arg})"
    local, proj = fields(v, "local proj")
    require(type(local) is int, "invalid place")
    if op == "Len":
        require(local == 0 and proj == [], "length of a different slice")
        return ".length"
    require(op == "Load", "unexpected rvalue")
    if proj == []:
        return f"(.copy {slot(local)})"
    require(local == 0 and type(proj) is list and len(proj) == 1, "unexpected load")
    (index,) = fields(proj[0], "Index")
    return f"(.load {slot(index)})"


def statement(node):
    op, v = tag(node)
    if op == "Let":
        dst, rhs = fields(v, "dst rv")
        return f".write {slot(dst)} {rvalue(rhs)}"
    if op == "Assign":
        place, src = fields(v, "place src")
        local, proj = fields(place, "local proj")
        require(proj == [] and slot(local) in (3, 4), "assignment to immutable local")
        return f".write {local} {operand(src)}"
    if op == "BoundsCheck":
        dst, index, place = fields(v, "dst index place")
        local, proj = fields(place, "local proj")
        require(type(local) is int and local == 0 and proj == [], "different bounds base")
        return f".write {slot(dst)} (.bound {copy_slot(index)})"
    if op == "Return":
        (x,) = fields(v, "value")
        return ".ret " + operand(x)
    require(op == "If", "unexpected statement")
    cond, yes, no = fields(v, "cond then_block else_block")
    require(no == [], "nonempty else")
    return f".branch {copy_slot(cond)} {block(yes)}"


def instruction(s):
    kind, site = fields(s, "kind site")
    require(type(site) is int, "site")
    return kind


def block(body):
    require(type(body) is list, "Core block")
    return "[" + ", ".join(statement(instruction(s)) for s in body) + "]"


def reify(core: dict) -> str:
    """Return a Lean Program term. The caller binds the Core to its release."""
    fn = json.loads(json.dumps(core["fns"][22]),
                    object_hook=lambda d: {k: v for k, v in d.items() if k != "span"})
    body = fn.pop("body")
    locals_ = fn.pop("locals")
    require(fn == {"name": {"module": "reconciliation", "name": "mixed_kinds"},
                   "params": [{"local": 0, "mode": "Ref"}], "ret": "Bool",
                   "decreases": [], "effects": [], "requires": [], "ensures": [],
                   "intrinsic": None, "test": False, "public": False}, "selector signature")
    usize, byte, flag = {"Int": "Usize"}, {"Int": "U8"}, "Bool"
    types = [{"Slice": byte}, usize, flag, usize, usize, flag, usize, byte, usize,
             usize, byte, flag, usize, usize, usize, usize, flag]
    for i, (local, expected) in enumerate(zip(locals_, types, strict=True)):
        ty, ghost, mut, _ = fields(local, "ty ghost mutable origin")
        require(ty == expected and ghost is False and mut is (i in (3, 4)), "selector local")
    (pos,) = [i for i, s in enumerate(body) if "While" in instruction(s)]
    (loop,) = fields(instruction(body[pos]), "While")
    head, cond, steps, _, _ = fields(loop, "head cond body invariants decreases")
    return ("{ before := " + block(body[:pos]) + ", head := " + block(head)
            + f", cond := {copy_slot(cond)}, body := " + block(steps)
            + ", after := " + block(body[pos+1:]) + " }")


# Locations in the retained chain images, counted in instruction words.
# The first comparison uses the flag column length. Entry establishes its
# equality to kind length before reaching this path.
LAYOUT = {
    1001: (75, 177, 756, 814),
    1008: (74, 177, 756, 813),
    989: (74, 171, 749, 799),
}


def peel(x, offset, bits):
    """Select a packed lane, preserving every arithmetic and logical operation."""
    z = arm.z
    while True:
        require(0 <= offset <= x.size() - bits, "partial selector operation")
        op = x.decl().kind()
        if op == z.Z3_OP_EXTRACT:
            offset += x.params()[1]
            x = x.arg(0)
        elif op == z.Z3_OP_CONCAT and x.num_args() == 2:
            width = x.arg(1).size()
            if offset >= width:
                offset -= width
                x = x.arg(0)
            else:
                require(offset + bits <= width, "split selector lane")
                x = x.arg(1)
        elif op == z.Z3_OP_BOR and x.num_args() == 2 and z.eq(x.arg(0), x.arg(1)):
            x = x.arg(0)
        else:
            return x, offset


def lane_index(x, offset, positions):
    """Recognize exactly AND(UXTL32(UXTL16(UXTL8(NOT(CMEQ8)))), 1)."""
    z = arm.z
    require(x.decl().kind() == z.Z3_OP_BAND and x.num_args() == 2, "expected AND mask")
    value, mask = (peel(y, offset, 64) for y in x.children())
    if z.is_bv_value(value[0]):
        value, mask = mask, value
    require(z.eq(mask[0], arm.bv(1)) and mask[1] == 0, "unexpected lane mask")
    x, offset = value
    for width in (64, 32, 16):
        require(x.decl().kind() == z.Z3_OP_ZERO_EXT and x.size() == width
                and x.arg(0).size() == width//2 and offset == 0, "unexpected widening")
        x, offset = peel(x.arg(0), 0, width//2)
    require(x.decl().kind() == z.Z3_OP_BNOT, "expected inverted comparison")
    x, offset = peel(x.arg(0), offset, 8)
    require(offset == 0 and x.decl().kind() == z.Z3_OP_ITE and z.is_eq(x.arg(0))
            and z.eq(x.arg(1), arm.bv(255, 8)) and z.eq(x.arg(2), arm.bv(0, 8)), "expected CMEQ8")
    pair = []
    for arg in x.arg(0).children():
        require(arg.size() == 8, "expected byte comparison")
        b, offset = peel(arg, 0, 8)
        require(offset == 0 and b in positions, "expected kind byte")
        pair.append(positions[b])
    i, j = sorted(pair)
    require(j == i+1, "nonadjacent comparison")
    return i


def reduction(result, kinds):
    """Keep each complete 64-bit addition and recognize the exact leaf operations."""
    positions = {v: i for i, v in enumerate(kinds)}
    require(result.size() == 64 and len(positions) == 257, "unexpected selector inputs")

    def visit(term):
        x, offset = peel(term, 0, 64)
        if x.decl().kind() == arm.z.Z3_OP_BADD:
            require(x.size() == 64 and x.num_args() == 2, "not a complete pairwise add")
            return f"(.add {visit(x.arg(0))} {visit(x.arg(1))})"
        return f"(.leaf {lane_index(x, offset, positions)})"

    return visit(result)


def project(words):
    """Execute the unique path to the count branch, retaining the real X8."""
    z = arm.z
    gate, entry, stop, mixed = LAYOUT[len(words)]
    cpu = arm.CPU(arm.LENS, arm.S, arm.ROW, None, arm.LAYOUTS[len(words)][0])
    checked_shape = False
    for pc in range(gate):
        jump = cpu.step(pc, words[pc])
        if jump is not None:
            test, target = jump
            require(test is not True and not entry <= target <= stop, "unexpected selector edge")
            checked_shape |= z.eq(test, z.Not(arm.LENS[7] == arm.N))
    require(checked_shape, "missing equality of kind and flag lengths")
    require(not cpu.reads, "sample reads before the size check")
    test, target = cpu.step(gate, words[gate])
    require(target == entry and z.eq(test, z.UGE(arm.LENS[7], 1024)), "sample gate")
    for pc in range(entry, stop):
        require(cpu.step(pc, words[pc]) is None, "unexpected control flow in selector")
    require(cpu.reads == set(range(257)), "sample read set")
    safety = [z.UGT(arm.N, 0), *(z.UGE(arm.N, end) for end in range(17, 258, 16))]
    require(all(z.eq(x, y) for x, y in zip(cpu.safety, safety, strict=True)), "sample bounds")
    x8 = cpu.read(8)
    require(cpu.step(stop, words[stop]) is None, "expected compare")
    test, target = cpu.step(stop+1, words[stop+1])
    require(target == mixed and z.eq(test, z.UGE(x8, 96)), "sample threshold")
    arm.check_sum(x8, cpu.kinds)
    return reduction(x8, cpu.kinds)


def source_controls(fn):
    """Real field edits after the digest gate. Lean must distinguish each AST."""
    tests = [
        ("size gate", 1, "Let rv Binary rhs Const Int value", "1023"),
        ("short return", 3, "Return value Const Bool", True),
        ("loop trip count", 7, "Let rv Binary rhs Const Int value", "257"),
        ("second bound", 11, "BoundsCheck index Copy", 3),
        ("mismatch", 13, "Let rv Binary rhs Copy", 7),
        ("increment", 16, "Let rv Binary rhs Const Int value", "2"),
        ("threshold", 21, "Let rv Binary rhs Const Int value", "95"),
    ]

    def scan(body):
        for s in body:
            yield s["site"], s["kind"]
            op, v = tag(s["kind"])
            if op == "While":
                yield from scan(v["head"])
                yield from scan(v["body"])
            elif op == "If":
                yield from scan(v["then_block"])

    for label, site, path, value in tests:
        edit = deepcopy(fn)
        place = dict(scan(edit["body"]))[site]
        *keys, final = path.split()
        for key in keys:
            place = place[key]
        place[final] = value
        yield label, reify({"fns": [None]*22 + [edit]})


def machine_controls(words):
    gate, _, stop, _ = LAYOUT[len(words)]
    rejected = {}
    for label, pc, bit in (("sample gate", gate, 0), ("sample threshold", stop, 10),
                           ("different vector count", stop-3, 5)):
        edit = list(words)
        edit[pc] ^= 1 << bit
        try:
            project(edit)
        except ValueError as exc:
            require(str(exc) == label, f"unrelated mutation failure: {exc}")
            rejected[label] = pc
        else:
            raise ValueError(f"accepted changed instruction at {pc}")
    return rejected


def driver(program, tree, controls):
    code = f"""import AdaptiveSelectorTree
namespace NiuePay.Selector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def archived : Program := {program}
def measured : Reduction := {tree}

theorem same : archived = released := by rfl
theorem complete : sort measured.indices = List.range 256 := by decide
theorem measuredCount (kind : Bytes) :
    (measured.value kind).toNat = changes kind 256 :=
  exactReduction measured kind complete

theorem measuredResult (size flags : BitVec 64) (kind : Bytes) (shape : flags = size) :
    execute archived size kind =
      some (decide (1024 ≤ flags.toNat ∧ 96 ≤ (measured.value kind).toNat)) ∧
    (1024 ≤ flags.toNat → ∀ j : Nat, j < 257 → j < size.toNat) := by
  subst flags
  rw [same]
  refine ⟨matchesReduction measured kind size complete, ?_⟩
  intro h j hj
  omega

#print axioms same
#print axioms complete
#print axioms measuredCount
#print axioms measuredResult
"""
    for term in controls.values():
        code += f"example : ({term} : Program) ≠ released := by intro h; cases h\n"
    return code + "end NiuePay.Selector\n"


PRINTS = {
    "AdaptiveSelector": ("Selector", "exactResult changes_le exactSample matchesSample"),
    "AdaptiveSelectorTree": ("Selector", "masked_exact flatten exactReduction matchesReduction"),
    "AdaptiveSelectorRelease": ("Selector", "same complete measuredCount measuredResult"),
}


def prove(out, lean_bin, generated):
    modules = {}
    for name in PRINTS:
        data = generated.encode() if name == "AdaptiveSelectorRelease" else (
            HERE / (name + ".lean")).read_bytes()
        (out / (name + ".lean")).write_bytes(data)
        modules[name] = data
    checked = av.verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    require(checked["lean"].startswith("Lean (version 4.30.0,"), "expected Lean 4.30.0")
    result = {}
    for name, data in modules.items():
        require((out / (name + ".lean")).read_bytes() == data, "proof source changed")
        result[name] = {"sha256": sha256(data).hexdigest(),
                        "theorems": count_verify.checked(name, out, prints=PRINTS)}
    return {"lean": checked["lean"], "modules": result}


def audit(machine, lean_bin, out, *, mutations=False):
    builds = {
        "adaptive": ("niuepay-range-checks/faster-chain", av.caller.GUARDED),
        "valid-first": ("niuepay-valid-first/first/chain", av.caller.OPTIMIZED),
        "payment-first": ("niuepay-payment-first/chain", av.caller.PAYMENT_FIRST),
        "residual": ("niuepay-residual/chain", av.residual.BUILD.batch),
    }
    out.mkdir()
    programs, trees, reports = set(), set(), {}
    for name, (folder, digest) in builds.items():
        root = machine / name
        report = av.release(root, name)
        raw = (root / "package/target/release" / av.source.PACKAGE).read_bytes()
        require(av.source.digest("artifact", raw) == report["artifact"], "artifact changed")
        core = json.loads(raw)
        programs.add(reify(core))
        body = av.arm.linked(machine.parent / folder / "measure")
        require(sha256(body).hexdigest() == digest, "unrecognized batch body")
        words = struct.unpack(f"<{len(body)//4}I", body)
        trees.add(project(words))
        gate, entry, stop, mixed = LAYOUT[len(words)]
        report.update(batch=digest, size_branch=gate, sample_start=entry,
                      sample_compare=stop, mixed_destination=mixed)
        if mutations:
            report["negative_controls"] = machine_controls(words)
        reports[name] = report
    require(len(programs) == len(trees) == 1, "different selectors")
    # All four releases have the same reification and the same reduction.
    controls = dict(source_controls(core["fns"][22])) if mutations else {}
    program, tree = programs.pop(), trees.pop()
    proof = prove(out, lean_bin, driver(program, tree, controls))
    report = {**proof, "builds": reports, "core_controls": list(controls),
              "tree_sha256": sha256(tree.encode()).hexdigest(),
              "scope": "Core selector and normalized reduction for all bytes and lengths",
              "assumptions": [
                  "Equal flag and kind lengths at the selector gate on the sampled path",
                  "Kind byte j in the Core slice is input byte j in the lifted ARM64 loads",
                  "Core projection, Mach-O reader, ARM64 lifting and selection of packed lanes",
              ]}
    (out / "selector.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--machine", type=Path, required=True,
                        help="niuepay-machine, alongside the four timing archives")
    parser.add_argument("--lean-bin", type=Path, required=True, help="trusted Lean 4.30.0 bin")
    parser.add_argument("--output", type=Path, help="new proof directory to keep")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="adaptive-selector-") as temp:
        out = args.output or Path(temp) / "proof"
        report = audit(args.machine.resolve(), args.lean_bin, out, mutations=args.mutations)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
