"""Test the generated C dependency boundary and its profile assumptions.

With --snapshot, run the linked caller and a one-step halted control.
The halt is deliberately outside the enabled retail profile.
"""
import argparse
from hashlib import sha256
from importlib.util import find_spec
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import vector_hidden as hidden, vector_segments as seg
    else:
        import vector_hidden as hidden
        import vector_segments as seg

    sail, check = hidden.vector_sail, hidden.check

OBJECT = "3ce897f413404b580ddac980f4cca91d20a02844a4e4c1e732bcde0dccd21f1f"
CALLER = "9da3d737ee42ea64eee5022b9666d2ac43cddfa81158645372d6cbe1d9613b27"
HARNESS = r"""
#define main adapter_main
#include "vector_sail.c"
#undef main
struct zEDSCR_Type {uint64_t zbits;};
extern struct zEDSCR_Type z_EDSCR;
extern uint64_t zTPIDR_EL0;
extern bool zHalted(unit);
int main(void) {
    boot();
    uint64_t mode, pc;
    receive(&mode, sizeof(mode));
    require_ok(mode <= 2 && !zHalted(UNIT), "unexpected boot state");
    if (mode == 1) zTPIDR_EL0 ^= UINT64_MAX;
    /* v8_base.sail DebugHalt_EDBGRQ. TopLevel tests Halted before fetch. */
    if (mode == 2) z_EDSCR.zbits = (z_EDSCR.zbits & ~UINT64_C(63)) | 0x13;
    require_ok(zHalted(UNIT) == (mode == 2), "unexpected debug state");
    receive(&pc, sizeof(pc));
    run(pc);
    receive(&pc, sizeof(pc));
    require_ok(pc == 0, "expected one trial");
    model_fini();
    return 0;
}
"""


def control_program(work, snapshot, runtime, gmp, cached_object):
    sail.prepare(snapshot, runtime, work)
    model = (work/"armv9.c").read_bytes()
    for decl in (b"struct zEDSCR_Type {uint64_t zbits;};", b"struct zEDSCR_Type z_EDSCR;",
                 b"uint64_t zTPIDR_EL0;", b"bool zHalted(unit);"):
        check(decl in model, "different control declaration")
    (work/"controls.c").write_text(HARNESS)
    flags = ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG"]
    if cached_object:
        data = hidden.read_regular(cached_object, 80_000_000, "invalid generated model object")
        check(sha256(data).hexdigest() == OBJECT, "wrong model object")
        (work/"armv9.o").write_bytes(data)
    else:
        subprocess.run(flags+["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=work, check=True)
    subprocess.run(flags+["-O2", "-o", "controls", "controls.c", "armv9.o",
                          *(k for k in sail.LIB if k.endswith(".c")), "-L", str(gmp.resolve()/"lib"),
                          "-lgmp", "-lz"], cwd=work, check=True)
    return work/"controls"


def controls(snapshot, runtime, gmp, image, cached_object):
    code = hidden.read_regular(image, 1 << 20, "invalid chain")
    check(sha256(code).hexdigest() == hidden.schedule.IMAGES[0], "wrong caller image")
    first = seg.opening()
    pc = first.registers["pc"]
    address = pc-seg.BASE
    check(code[address:address+4] == bytes.fromhex("ff8300d1"), "wrong first instruction")
    ce = seg.ce
    desc = b"".join(ce.pack(ce.ROWS, p, ce.ROWS) for p in ce.BASES)
    spans = seg.install(0, first, [(ce.CAPTURE, ce.pack(ce.HEADER)), (ce.HEADER, desc), (seg.BASE, code)], ())
    reads = [(p, len(b)) for p, b in spans]

    def trial(mode, bound):
        with sail.running(prog) as machine:
            machine.p.stdin.write(sail.pack(mode))
            return machine.run(pc, seg.ENTRY, bound, first.registers, spans, reads)

    with TemporaryDirectory(prefix="sail-registers-") as tmp:
        prog = control_program(Path(tmp), snapshot, runtime, gmp, cached_object)
        expected = dict(first.registers, pc=pc+4, sp=first.registers["sp"]-32)
        unchanged = [data for _, data in spans]
        check(trial(0, 1) == (1, expected, unchanged), "expected SUB SP, SP, #32")
        check(trial(2, 1) == (1, first.registers, unchanged), "halted state advanced")
        steps, result, memory = trial(0, 1024)
        check(steps == 96 and result["pc"] == seg.ENTRY and
              (steps, result, memory) == trial(1, 1024), "caller changed with TPIDR_EL0")
        response = b"".join((sail.pack(0x5341494c, steps, result["pc"]),
                             sail.pack(*(result[k] for k in sail.SCALAR)),
                             *(result[k].to_bytes(16, "little") for k in sail.Q), *memory))
        check(sha256(response).hexdigest() == CALLER, "wrong first caller state")
    return dict(steps=steps, caller_sha256=CALLER, model=sail.MODEL, tpidr_el0="all bits flipped",
                boot_pc=hex(pc), next_pc=hex(pc+4), halted_pc=hex(pc), debug_status=0x13,
                scope="single-step debug halt outside the enabled profile and first caller segment")



@unittest.skipUnless(AVAILABLE, "requires the ARM64 qualification environment")
class Model(unittest.TestCase):
    def test_wrong_snapshot(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"model"
            p.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "snapshot"):
                hidden.audit(p, None, None, None)

    def test_guard(self):
        text = """word = zmergez3var.ztup1;
          zword = zmergez3var.ztup1;
          zmsb = (safe_rshift(UINT64_MAX, 64 - 4) & (zword >> INT64_C(28)));
          za = (zmsb == UINT64_C(0xb));
          if (za) {
              zlsb = (safe_rshift(UINT64_MAX, 64 - 2) & (zword >> INT64_C(0)));
              zb = (zlsb == UINT64_C(0b11));
          } else {  zb = false;  }
          zc = zb;
          if (zc) {
              zd = lt(zSEE, ztag);
          } else {  zd = false;  }
          if (!(zd)) {"""
        self.assertEqual(hidden.guard_mask(text, 1), (0xf0000003, 0xb0000003))
        for old, new in (("zb = false", "zb = true"), ("64 - 4", "64 - 5"),
                         ("0xb", "0x10"), ("INT64_C(0)", "INT64_C(29)"),
                         ("zword >>", "zother >>"), ("if (!(zd))", "if (zd)")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                hidden.guard_mask(text.replace(old, new), 1)

    def test_full_literal(self):
        text = """zopcode = zmergez3var.ztup1;
          za = (zopcode == UINT64_C(0xD500405F));
          if (!(za)) {"""
        self.assertEqual(hidden.guard_mask(text, 66), (0xffffffff, 0xd500405f))

    def test_isa_choice(self):
        root = "z__TryDecodeExecute"
        branches = hidden.A32 | {"zExecuteA64"}
        edges = {name: set() for name in branches}
        edges[root] = branches
        refs = {name: {name} for name in edges}
        for dispatch, expected in ((None, branches), (set(), {"zExecuteA64"})):
            reach, used = hidden.closure(edges, refs, [root], dispatch)
            self.assertEqual(reach, used)
            self.assertEqual(reach, expected | {root})

    def test_reachability(self):
        root, decode = hidden.STEP, "z__DecodeA64_LoadStore"
        edges = {root: {decode, "zcycle"}, decode: {"zdecode_a", "zdecode_b"},
                 "zdecode_a": {"zfetch"}, "zdecode_b": {"zother"}, "zfetch": {"zfetch"},
                 "zother": set(), "zcycle": {root}, "zunused": set()}
        refs = {f: set() for f in edges}
        refs["zfetch"].add("translation")
        refs["zother"].add("other")
        refs["zcycle"].add("control")
        tags = {"zdecode_a"}
        narrow, kept = hidden.closure(edges, refs, [root], tags)
        all_nodes, kept_all = hidden.closure(edges, refs, [root])
        self.assertEqual(kept, {"translation", "control"})
        self.assertEqual(kept_all, {"translation", "control", "other"})
        self.assertNotIn("zunused", all_nodes)
        graph = hidden.export_graph(["control", "translation", "other", "escaped", "unused"],
                                    edges, refs, narrow, all_nodes, {"escaped"}, tags)
        keys = graph["functions"]
        self.assertEqual(graph["disabled"], 1)
        self.assertEqual(int(graph["gated"][0], 16), keys[decode] | keys["zdecode_b"] << 16)
        self.assertEqual(keys[root] & 3, 3)
        self.assertEqual(keys["zother"] & 3, 2)
        self.assertEqual(keys["zunused"] & 3, 0)
        self.assertEqual(graph["refs"][3:], [hex(keys[root]), "0x0"])
        # A new reference from a reached function expands the dependency set.
        refs["zfetch"].add("other")
        self.assertEqual(hidden.closure(edges, refs, [root], tags)[1], kept_all)
        # A call outside decoder dispatch must never be filtered by name.
        edges["zcycle"].add("zdecode_b")
        self.assertIn("zdecode_b", hidden.closure(edges, refs, [root], tags)[0])

    def test_escaped(self):
        body = b"zstart(zvisible);"
        src = (body+b"void helper(void) { touch(&zoutside); }\n"
               b"void model_init(void) {\n  init(&zalias);\n}\n"
               b"void model_fini(void) {\n}\n")
        _, refs, escaped, extra = hidden.identifiers(
            src, {b"zstart": (0, len(body))},
            {b"zvisible": "V", b"zoutside": "O", b"zalias": "A"})
        self.assertEqual(refs["zstart"], {"V"})
        self.assertEqual(escaped, {"O", "A"})
        self.assertEqual(extra, {"O"})

    def test_invalid_numbers(self):
        self.assertEqual(hidden.chunks([1, 65535, 2], 16, 2), ["0xffff0001", "0x2"])
        for value in (0, -1, 1 << 16):
            with self.assertRaisesRegex(ValueError, "identifier"):
                hidden.chunks([value], 16, 1)

    def test_incomplete_graph(self):
        with self.assertRaisesRegex(ValueError, "register"):
            hidden.declarations(b"// register SEE\nsail_int zSEE;\n")
        with self.assertRaisesRegex(ValueError, "index"):
            hidden.boundaries(b"unit zstep_model(void)\n{\n}\n")
        with self.assertRaisesRegex(ValueError, "graph"):
            hidden.graph_source(dict(graph=dict(root=1, ordinary=["bad"], refs=[], gated=[])))

    def test_projection(self):
        data = dict(registers=[f"x{i:04d}" for i in range(1391)],
                    sites=[(i*4, i) for i in range(971)],
                    support=[0], excluded=list(range(1, 1391)),
                    support_all=[0, 1], excluded_all=list(range(2, 1391)))
        self.assertIn(b"def maskAll : Nat := 0x3", hidden.lean_source(data))
        with self.assertRaisesRegex(ValueError, "partition"):
            hidden.lean_source(dict(data, support=[]))
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            hidden.lean_source(dict(data, support_all=[], excluded_all=list(range(1391))))
        with self.assertRaisesRegex(ValueError, "sites"):
            hidden.lean_source(dict(data, sites=data["sites"][::-1]))
        with self.assertRaisesRegex(ValueError, "register"):
            hidden.lean_source(dict(data, registers=data["registers"][:-1]))


if __name__ == "__main__":
    if "--snapshot" in sys.argv:
        parser = argparse.ArgumentParser(description=__doc__)
        for key in ("snapshot", "runtime", "gmp", "image", "cached-object"):
            parser.add_argument("--"+key, type=Path, required=key != "cached-object")
        print(json.dumps(controls(**vars(parser.parse_args())), indent=2))
    else:
        unittest.main()

