"""Lift the release field backpatch, overlap dispatch, embedded prefix and writer finalization calls."""

import argparse
from itertools import product
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from crc16 import signed
from field_marks import Marker, bind, prove as prove_fields, wrappers
from flow import linkage
from length_write import Trace, Val, W, arith, lit, prove as prove_prefix, width_partition_lemmas
from macho import Image, require
from norito import sha, write_json
from utf8 import Routine


class FieldTrace(Trace):
    def __init__(self, layout, k, region):
        super().__init__(k, "fit", layout != 0)
        self.reserved = 1 if self.compact else 8
        self.extra = self.width - self.reserved
        self.region = region
        self.base = Val(4096, "base")
        self.layout = layout
        at = self.start.n
        child = at + self.reserved + self.value.n
        child, limit = {
            "beyond": (child, child - 1),
            "order": (at - 1, at + 2),
            "reservation": (at, at + 2),
            "capacity": (child, child),
            "fit": (child, child + self.extra + 3),
        }[region]
        self.child, self.end = Val(child, "child"), Val(limit, "lim")
        self.moves = 0

    def hypotheses(self):
        r, extra = self.reserved, self.extra
        domain = {
            "beyond": "lim < child",
            "order": "child ≤ lim ∧ child < pos",
            "reservation": f"child ≤ lim ∧ pos ≤ child ∧ child < pos + {r}",
            "capacity": f"child ≤ lim ∧ pos + {r} ≤ child ∧ lim < child + {extra}",
            "fit": f"pos + {r} ≤ child ∧ child + {extra} ≤ lim",
        }[self.region]
        width = ""
        if self.region in ("fit", "capacity"):
            width = f"(_size : v = child - (pos + {r})) (_class : {self.lo} ≤ v ∧ v < {self.hi}) "
        variables = "base pos child lim v" if width else "base pos child lim"
        return (f"({variables} : Int) (_hp : 0 ≤ pos ∧ pos < {W}) "
                f"(_hc : 0 ≤ child ∧ child < {W}) (_hl : 0 ≤ lim ∧ lim < {W}) "
                f"(_address : 0 ≤ base ∧ base + lim < {W}) {width}(_region : {domain})")

    def lemma(self, name):
        guards = " ∧\n    ".join(self.guards) or "True"
        return (f"theorem {name} {self.hypotheses()} :\n"
                f"    {guards} := by\n  repeat' constructor\n  all_goals omega\n")


def execute(r, imports, t, branches=None):
    # An exact matched prologue/epilogue saves and restores every callee-saved
    # register used below. X3 carries the Layout in W3; ANDS discards the high bits.
    r.fixed(0, [0xA9BB67FA, 0xA9015FF8, 0xA90257F6, 0xA9034FF4, 0xA9047BFD, 0x910103FD])
    x = {0: "desc", 1: t.start, 2: t.child, 3: "layout-word", 31: lit(0)}
    pc = 24
    flags = None
    for step in range(320):
        w = r.get(pc)
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        next_pc = pc + 4

        def test(a, relation, b, invert=False, *, branch=False):
            result = t.compare(a, relation, b) != invert
            if branch and branches is not None:
                predicate = f"(({a.term} : Int) {relation} ({b.term} : Int))"
                branches.append((r.base + pc, "¬ " + predicate if invert else predicate, result))
            return result

        def cond(cc, *, branch=False):
            a, b = flags
            if cc in (0, 1):
                return test(a, "=", b, bool(cc), branch=branch)
            if cc in (2, 3):
                return test(b, "≤", a, cc == 3, branch=branch)
            if cc in (8, 9):
                return test(b, "<", a, cc == 9, branch=branch)
            raise ValueError(f"unsupported field condition {cc}")

        if w == 0xA9447BFD:
            r.fixed(pc, [0xA9447BFD, 0xA9434FF4, 0xA94257F6, 0xA9415FF8, 0xA8C567FA, 0xD65F03C0])
            ok = t.region == "fit"
            t.expect(x[0], "=", lit(int(ok)))
            t.expect(x[1], "=", arith(t.child, "+", lit(t.extra)) if ok else lit(0))
            require(t.moves == int(ok and t.extra > 0), "missing or spurious field move")
            require(len(t.stores) == (t.width if ok else 0), "missing or spurious prefix bytes")
            return 6 + step + 6
        if w & 0xFFC00000 == 0xF9400000:
            require(x[n] == "desc" and (w >> 10 & 4095) in (0, 1), "unexpected descriptor load")
            x[d] = (t.base, t.end)[w >> 10 & 4095]
        elif w == 0xF2407C77:  # ANDS X23,X3,#0xffffffff
            require(x[3] == "layout-word", "wrong layout source")
            x[23] = lit(t.layout)
            flags = x[23], lit(0)
        elif w & 0xFFE00000 in (0x52800000, 0xD2800000):
            x[d] = lit(w >> 5 & 65535)
        elif w & 0xFFE0FFE0 == 0xAA0003E0:
            x[d] = x[m]
        elif w & 0xFFC0001F == 0xF100001F:
            flags = x[n], lit(w >> 10 & 4095)
        elif w & 0xFFC00000 == 0x91000000:
            require(31 not in (n, d), "SP arithmetic outside checked frame")
            x[d] = t.word(arith(x[n], "+", lit(w >> 10 & 4095)))
        elif w & 0xFFE0FC00 in (0x8B000000, 0xCB000000, 0xEB000000):
            a, b = x[n], x[m]
            require(isinstance(a, Val) and isinstance(b, Val), "non-word field arithmetic")
            if w >> 29 & 1:
                flags = a, b
            if d != 31:
                value = t.word(arith(a, "-" if w >> 30 & 1 else "+", b))
                if d == 19:
                    t.expect(value, "=", t.value)
                    value = t.value
                x[d] = value
        elif w & 0xFFE00C00 in (0x9A800000, 0x9A800400):
            if cond(w >> 12 & 15):
                x[d] = x[n]
            elif w >> 10 & 1:
                x[d] = t.word(arith(x[m], "+", lit(1)))
            else:
                x[d] = x[m]
        elif w & 0xFFC0FC00 == 0xD340FC00:
            x[d] = t.lsr(x[n], w >> 16 & 63)
        elif w & 0xFFFFFC00 == 0x32190000:
            x[d] = ("continuation", x[n])
        elif w & 0xFFE0FC00 in (0x38206800, 0xF8206800):
            t.expect(x[n], "=", t.base)
            continued = isinstance(x[d], tuple)
            if t.extra:
                require(t.moves == 1, "backpatch overwrites source before moving it")
            value = x[d][1] if continued else x[d]
            t.store(x[m], value, 1 << (w >> 30), continued)
        elif w & 0xFF000010 == 0x54000000:
            if cond(w & 15, branch=True):
                next_pc = pc + 4 * signed(w >> 5 & 0x7FFFF, 19)
        elif w & 0x7E000000 == 0x34000000:
            require(w >> 31, "narrow CBZ on word-sized argument")
            if test(x[d], "=", lit(0), bool(w >> 24 & 1), branch=True):
                next_pc = pc + 4 * signed(w >> 5 & 0x7FFFF, 19)
        elif w >> 26 == 5:
            next_pc = pc + 4 * signed(w & 0x3FFFFFF, 26)
        elif w >> 26 == 0x25:
            target = r.base + pc + 4 * signed(w & 0x3FFFFFF, 26)
            require(imports.get(target) == "_memmove" and not t.stores and t.moves == 0, "invalid field move")
            src = arith(t.start, "+", lit(t.reserved))
            dst = arith(src, "+", lit(t.extra))
            t.expect(x[0], "=", arith(t.base, "+", dst))
            t.expect(x[1], "=", arith(t.base, "+", src))
            t.expect(x[2], "=", t.value)
            t.expect(arith(dst, "+", t.value), "≤", t.end)
            t.expect(src, "<", dst)
            t.expect(lit(t.extra), "<", t.value)
            t.moves += 1
            x = {k: v for k, v in x.items() if k >= 19}
            flags = None
        else:
            raise ValueError(f"unhandled field instruction {w:08x} at +{pc:x}")
        require(all(k < 18 or 19 <= k <= 26 or k == 31 for k in x) and x[31] == lit(0),
                "unsaved, platform or zero register modified")
        pc = next_pc
    raise ValueError("field trace exceeded the u64 width bound")


PARTITION = """theorem field_regions (p c l r e : Int) :
    l < c ∨ (c ≤ l ∧ c < p) ∨ (c ≤ l ∧ p ≤ c ∧ c < p+r) ∨
    (c ≤ l ∧ p+r ≤ c ∧ l < c+e) ∨ (p+r ≤ c ∧ c+e ≤ l) := by omega
"""


def field_cases():
    for layout in range(3):
        for region in ("beyond", "order", "reservation"):
            yield layout, 1, region
        for k in range(1, 11 if layout else 2):
            yield layout, k, "fit"
            if layout and k > 1:
                yield layout, k, "capacity"


def lift(r, imports):
    paths = {}
    for layout, k, region in field_cases():
        t = FieldTrace(layout, k, region)
        execute(r, imports, t)
        paths.setdefault(t.lemma("FIELD_PATH"), f"field_{layout}_{k}_{region}")
    lemmas = [PARTITION, *width_partition_lemmas()]
    lemmas.extend(body.replace("FIELD_PATH", name) for body, name in paths.items())
    return lemmas


def progress_inputs(image, core, *, encoder=False):
    """Observe the actual branches with the independent symbolic interpreter."""
    bind(core)
    ids = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(core["fns"])}
    entries = image.core_entries(core)
    pc, code = entries[ids["payload", "finish_field"]]
    payload = Routine(pc, code)
    imports, _ = linkage(image)
    rows = []
    for layout, width, region in field_cases():
        trace = FieldTrace(layout, width, region)
        guards = []
        cost = execute(payload, imports, trace, guards)
        rows.append([layout, width, region, cost, guards])
    data = dict(pc=pc, image_sha256=sha(image.data), rows=rows)
    if encoder:
        caller, wrapper = entries[ids["encoder", "finish_field"]]
        writer = Routine(caller, wrapper)
        for state in product(range(3), range(2), range(2), range(2), range(2)):
            marker = Marker("finish_field", *state)
            marker.exec(writer, pc)
            marker.verify()
        require(len(writer.seen) == len(writer.words), "uninterpreted writer instruction")
        return encoded(dict(data, caller=caller)), code, wrapper
    memmove, = [p for p, symbol in imports.items() if symbol == "_memmove"]
    return encoded(dict(data, memmove=memmove, partition=PARTITION, widths=width_partition_lemmas()[-1])), code


def progress(image, core, out):
    from release.control_bounds import lean_module

    source, report = json.loads(run_checker("release/field_paths", ["progress"], progress_inputs(image, core),
                                            trailing=[HERE / "field_paths/walk.lean.inc"]))
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    lean_module(out, "FieldProgress", source)
    require(report["proof_sha256"] == sha((out / "FieldProgress.lean").read_bytes()), "changed field source")
    write_json(out / "field-progress.json", report)
    return report


def encoder_progress(image, core, out, field):
    from release.acyclic_progress import compile_module

    out, field = out.resolve(), field.resolve()
    data, code, writer = progress_inputs(image, core, encoder=True)
    inputs = (data, code, (field / "field-progress.json").read_bytes(),
              (field / "FieldProgress.lean").read_bytes(), writer)
    total, source, report = json.loads(run_checker("release/field_paths", ["compose"], inputs,
                                                   trailing=[HERE / "field_paths/writer.lean.inc"]))
    out.mkdir(parents=True, exist_ok=True)
    closure = [out, field]
    require(compile_module(out, "FieldTotal", total, closure) == report["total_sha256"], "changed totality source")
    compile_module(out, "Acyclic", "import ControlBounds\n" + (HERE / "acyclic_progress.lean.inc").read_text(), closure)
    require(compile_module(out, "FieldWriter", source, closure) == report["proof_sha256"], "changed wrapper source")
    write_json(out / "field-wrapper.json", report)
    return report


def mutations(routine, imports):
    # Each replacement is a valid A64 instruction affecting the admitted path.
    tests = [
        ("payload", "finish_field", "reserved-span guard", 0x6C, 1),
        ("payload", "finish_field", "width increment", 0x94, 3 << 10),
        ("payload", "finish_field", "memmove source", 0x17C, 1 << 16),
        ("payload", "finish_field", "memmove count", 0x184, 1 << 16),
        ("payload", "finish_field", "memmove target", 0x188, 1),
        ("payload", "finish_field", "prefix store index", 0x1D0, 1 << 16),
        ("payload", "finish_field", "returned cursor", 0x238, 1 << 16),
        ("encoder", "finish_field", "mark equality", 0x3C, 1),
        ("encoder", "seal", "open-field sentinel", 0x28, 1),
    ]
    rejected = []
    for module, name, label, at, mask in tests:
        original = routine(module, name)
        words = list(original.words)
        words[at // 4] ^= mask
        changed = Routine(original.base, struct.pack(f"<{len(words)}I", *words))
        def get(m, n):
            return changed if (m, n) == (module, name) else routine(m, n)

        try:
            if module == "payload":
                lift(changed, imports)
            else:
                wrappers(get, get("payload", "finish_field"))
        except (ValueError, KeyError):
            rejected.append(label)
            continue
        raise ValueError(f"field mutation survived: {label}")
    return rejected


def run(image, core, out):
    from release.span_writer_result import bind_prefix

    bind(core)
    bind_prefix(core)
    ids = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(core["fns"])}
    entries = image.core_entries(core)

    def routine(module, name):
        return Routine(*entries[ids[module, name]])

    pp = routine("payload", "finish_field")
    imports, _ = linkage(image)
    linked = {
        imports.get(pp.base + 4 * (i + signed(w & 0x3FFFFFF, 26)))
        for i, w in enumerate(pp.words) if w >> 26 == 0x25
    }
    require(linked == {"_memcpy", "_memmove"}, "unexpected field call graph")
    lemmas = lift(pp, imports)
    rows, kernels = wrappers(routine, pp)
    prove_prefix(lemmas, out / "patch")
    kernels.append(Path(__file__).with_name("FieldRelease.lean.inc").read_text())
    prove_fields(out / "wrappers", kernels)
    checks = mutations(routine, imports)
    (out / "mutations.json").write_text(json.dumps(checks, indent=2) + "\n")
    return [
        {"name": "payload::finish_field", "reachable_words": len(pp.seen), "requires_entries": [],
         "linked_imports": sorted(linked), "requires_imports": ["_memmove"],
         "runtime_assumptions": ["Darwin libc memmove preserves the source snapshot over the proven overlapping ranges"]},
        {"name": "encoder::finish_field", "reachable_words": rows["encoder::finish_field"],
         "requires_entries": ["payload::finish_field"]},
        {"name": "encoder::seal", "reachable_words": rows["encoder::seal"],
         "requires_entries": ["frame::seal_frame"]},
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--progress", action="store_true", help="check all payload field backpatch paths")
    mode.add_argument("--encoder", type=Path, metavar="PAYLOAD", help="check the encoder with a replayed payload")
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    image, core = Image(args.image), json.loads(args.core.read_bytes())
    if args.encoder:
        print(encoder_progress(image, core, args.out, args.encoder)["entries"])
    else:
        print(f"Checked {progress(image, core, args.out)['classes']} field backpatch classes")
