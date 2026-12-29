#!/usr/bin/env python3
"""Compose the per-word ARM64 effects into a symbolic access and ABI check.

Trusted inputs are the file pins, decoded one-step operations, symbolic
execution and Z3. Verify the entire scheduled chain under the layout in
LinkedService and the isolated guard for arbitrary header lengths. Include
all syntactic outcomes when checking the batch. This script never invokes
the supplied image.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

import z3 as z

if __package__:
    from . import isa_caller as caller, isa_crosscheck as cross, isa_memory as mem
else:
    import isa_caller as caller
    import isa_crosscheck as cross
    import isa_memory as mem

check = mem.check


def spans():
    """Lift the byte offset checks to a nonwrapping address in each region.

    A one-past-the-end address can be 2^64, so use 65 bits for upper
    bounds. The loop separately proves that a reached row is below
    the checked length. Each timed subspan also lies in its full column.
    """
    proofs = []

    def establish(name, bounds, claim):
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=30000)
        solver.add(*bounds)
        check(solver.check() == z.sat, "empty span assumptions " + name)
        solver.add(z.Not(claim))
        check(solver.check() == z.unsat, "unproved address span " + name)
        proofs.append(name)

    def wide(v):
        return z.ZeroExt(1, v)

    base, lo, n, i, byte = z.BitVecs("origin start count index byte", 64)
    limit = 1 << 64
    for width in (1, 8):
        for sliced in (False, True):
            size = caller.TOTAL if sliced else 65535
            fit = wide(base) + (caller.TOTAL if sliced else wide(n)) * width
            bounds = [z.ULE(n, size), z.ULT(i, n), z.ULT(byte, width),
                      z.ULE(fit, limit), base & (width-1) == 0]
            if sliced:
                bounds.append(z.ULE(wide(lo) + wide(n), size))
            else:
                bounds.append(lo == 0)
            first = base + lo * width
            elem = first + i * width
            ptr = elem + byte
            exact = wide(base) + (wide(lo) + wide(i))*width + wide(byte)
            establish(("slice" if sliced else "batch") + f"/{width}", bounds,
                      z.And(wide(ptr) == exact, z.ULT(wide(ptr), fit), elem & (width-1) == 0))
    for name, length in (("capture", 8), ("header", 192), ("output", 96)):
        establish(name, [z.ULE(wide(base)+length, limit), z.ULT(i, length)],
                  wide(base+i) == wide(base)+wide(i))
    # base here is the original closure SP. Check every byte below it,
    # including the pre-indexed saves and the last-byte boundary.
    depth = 176 + 160 + mem.FRAME
    establish("stack", [z.UGE(base, depth), base & 15 == 0, z.ULT(i, depth)],
              z.And(wide(base-depth+i) == wide(base)-depth+wide(i),
                    z.ULT(base-depth+i, base), (base-depth) & 15 == 0))
    return proofs


# Corrupt the actual instruction, re-decode it and require the relevant
# symbolic check to fail. None of these controls rely on a hash mismatch.
MUTATIONS = (
    ("batch", 34, 0xd10603ff, 0xd10643ff, "stack escape"),
    ("batch", 55, 0xa916c3ed, 0xa916c3ee, "corrupt saved state"),
    ("batch", 74, 0x54000c22, 0x54000c23, "selector bounds"),
    ("batch", 85, 0xf8687a99, 0xf8686a99, "unrecognized address"),
    ("batch", 129, 0x91000508, 0x91000108, "loop range or progress"),
    ("batch", 166, 0xa9000c1e, 0xa9000c12, "private state in scalar"),
    ("batch", 640, 0x3ccf11a5, 0x3ccf21a5, "selector window"),
    ("batch", 981, 0xa94567fa, 0xa945e7fa, "callee save"),
    ("adapter", 1, 0x54000082, 0x54000083, "guard refusal"),
    ("adapter", 63, 0xf90003e8, 0xf90003e7, "dead caller register"),
    ("adapter", 67, 0x910103e4, 0x9100c3e4, "descriptor mismatch"),
    ("adapter", 71, 0x9400cfca, 0x9400cfcb, "wrong batch edge"),
    ("closure", 21, 0x381c83a1, 0x381c83a0, "assertion arguments"),
    ("closure", 25, 0x54001fa1, 0x54001fa0, "assertion arguments"),
    ("closure", 267, 0xa900266a, 0xa900266b, "tuple permutation"),
    ("closure", 276, 0x9102c3ff, 0x910303ff, "misaligned caller SP"),
    ("closure", 278, 0xd10103a0, 0xd10123a0, "assertion arguments"),
)


def controls(code, bodies):
    failed = {}
    for name, pc, old, new, expected in MUTATIONS:
        check(struct.unpack_from("<I", bodies[name], pc*4)[0] == old, "stale mutation")
        modified = dict(code)
        modified[name] = code[name].copy()
        address = cross.REGIONS[name][0]+4*pc
        modified[name][pc], = mem.decode(struct.pack("<I", new), address)
        label = f"{name}[{pc}]"
        try:
            if name == "batch":
                mem.Analysis(modified[name]).explore(84 if 84 <= pc <= 166 else 0)
            else:
                caller.Caller(modified["closure"], modified["adapter"]).run()
        except ValueError as e:
            if expected not in str(e) or "unknown" in str(e):
                raise ValueError(f"unexpected rejection at {label}: {e}") from e
            failed[label] = str(e)
        else:
            raise ValueError(f"accepted {label}")
    return failed


def audit(image, mutations=False):
    digest, bodies = cross.image(image)
    code = {name: mem.decode(data, cross.REGIONS[name][0]) for name, data in bodies.items()}
    batch = mem.Analysis(code["batch"]).run()
    chain = caller.Caller(code["closure"], code["adapter"]).run()
    result = dict(image_sha256=digest, batch_sha256=sha256(bodies["batch"]).hexdigest(),
                  solver=z.get_version_string(), spans=spans(), batch=batch, caller=chain)
    if mutations:
        result["rejected"] = controls(code, bodies)
    return result



class Reader:
    """Run native memory requests in order against the symbolic state."""

    def observe(self, command, *args):
        if command == "heads":
            return mem.HEADS
        if command == "spans":
            return spans()
        if command == "empty":
            self.state = mem.State({}, {}, ())
        elif command == "write":
            self.state.write(args[0], mem.const(*args[1:]))
        elif command == "read":
            return self.state.read(*args).as_long()
        elif command == "cut":
            self.state = mem.cut(*args)
            self.analysis = mem.Analysis([])
        elif command == "live":
            return args[0] in self.state.memory
        elif command == "step":
            pc, word = args
            self.analysis.pc = pc
            op, = mem.decode(struct.pack("<I", word), mem.BATCH + 4*pc)
            self.analysis.step(self.state, op)
        elif command == "edge":
            head, phase = args
            state = mem.cut(head)
            analysis = mem.Analysis([])
            analysis.pc = head
            if phase >= 1:
                state.regs["x8"] += 1
            if phase == 2:
                state = state.fork(state.regs["x8"] != mem.N)
            analysis.edge(state, head, head)
        elif command == "backedge":
            self.analysis.pc = args[0]
            self.analysis.edge(self.state, args[0], args[0])
        elif command == "spill":
            self.state.write(args[0], mem.SAVED[args[1]])
        elif command == "drop":
            del self.state.regs[args[0]]
        elif command == "at_end":
            self.state = self.state.fork(mem.INDEX == mem.N)
        elif command == "minimum":
            self.state = self.state.fork(z.UGE(mem.N, args[0]))
        elif command == "invalid_shape":
            self.state = mem.interface().fork(z.Not(mem.VALID))
            self.analysis = mem.Analysis([])
        elif command == "finish":
            self.analysis.pc, x0, x1, self.state.written = args
            self.state.regs.update(x0=mem.const(x0), x1=mem.const(x1))
            self.analysis.finish(self.state, 0, mem.SAVED["x30"])
        else:
            raise ValueError("unknown memory request")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image", type=Path, required=True)
    p.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(p.parse_args())), indent=2))
