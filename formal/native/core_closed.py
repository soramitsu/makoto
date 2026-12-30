"""Prove termination and effect confinement for no-argument, capability-free Core entries."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from core_arm import run as execute
from core_arm import signed
from core_expr import Term, Terms, Unsupported, boolean, num
from core_memory import Slice
from core_source import WIDTHS, contract_domain, narrow_argument_domain
from core_stack import PointerByte, Saved, StackPointer, stack_read, stack_write
from macho import Image

FORMAL = Path(__file__).resolve().parents[1] / "lean"
CASES = {
    "simdutf8::invalid_span_and_empty_span",
    "simdutf8::utf8_cross_word_and_bounded_tail",
    "literal::literal_and_standard_checks",
    "payload::prefix_canonicality",
    "payload::scalar_payloads",
}
CONTRACTS = {
    "simdutf8::valid_utf8",
    "literal::prefix_crc",
    "payload::write_wide",
    "payload::read_wide",
    "payload::get_prefix",
}


@dataclass(frozen=True)
class Layout:
    size: int
    alignment: int
    # Fields whose representation has invalid bit patterns, as (offset,bytes,exclusive_limit).
    checks: tuple = ()


def abi_layout(core, ty):
    if ty == "Unit":
        return Layout(1, 1)
    if ty == "Bool":
        return Layout(1, 1, ((0, 1, 2),))
    if "Int" in ty:
        size = WIDTHS[ty["Int"]] // 8
        return Layout(size, size)
    if "Enum" in ty:
        count = len(core["types"][ty["Enum"]]["Enum"]["variants"])
        return Layout(4, 4, ((0, 4, count),))
    if "Array" in ty:
        elem, count = ty["Array"]
        if not count:
            return Layout(1, 1)
        item = abi_layout(core, elem)
        return Layout(
            item.size * count,
            item.alignment,
            tuple((i * item.size + o, s, n) for o, s, n in item.checks for i in range(count)),
        )
    if "Struct" in ty:
        size, align = 0, 1
        checks = []
        for field in core["types"][ty["Struct"]]["Struct"]["fields"]:
            item = abi_layout(core, field["ty"])
            size = (size + item.alignment - 1) // item.alignment * item.alignment
            checks.extend((size + o, s, n) for o, s, n in item.checks)
            size += item.size
            align = max(item.alignment, align)
        return Layout(max(1, (size + align - 1) // align * align), align, tuple(checks))
    if "Option" in ty:
        item = abi_layout(core, ty["Option"])
        # Requiring valid payload bytes even for None is conservative when this
        # representation is used as an incoming argument.
        fields = ((0, 1, 2),) + tuple((item.alignment + off, n, limit) for off, n, limit in item.checks)
        return Layout(item.alignment + item.size, item.alignment, fields)
    raise Unsupported("unsupported closed call ABI type")


@dataclass(frozen=True)
class GuardPointer:
    pass


class ClosedCalls:
    def __init__(self, core, img, terms, available):
        self.core = core
        self.t = terms
        self.img = img
        self.invocations = 0
        self.entries = {}
        self.used = set()
        for i, (addr, _) in img.core_entries(core).items():
            f = core["fns"][i]
            name = f["name"]["module"] + "::" + f["name"]["name"]
            if name in available:
                self.entries[addr] = (name, f)

    def step(self, w, regs, get, put):
        rd, rn = w & 31, w >> 5 & 31
        imm = w >> 10 & 4095
        pair = w >> 10 & 31
        if -3 not in regs:
            return False
        base = StackPointer(0) if rn == 31 else regs.get(rn)
        if w & 0xFFC00000 == 0xD1000000 and isinstance(base, StackPointer) and rd not in (18, 30, 31):
            regs[rd] = StackPointer(base.offset - imm)
        elif w & 0xFFC00000 == 0xF9400000 and isinstance(base, GuardPointer):
            if imm or rd >= 18:
                raise Unsupported("noncanonical system canary load")
            regs[rd] = self.t.var("processCanary", 64)
        elif (
            w & 0xFFC00000 == 0xF9400000
            and isinstance(base, int)
            and self.img.bind_names.get(base + imm * 8) == ("___stack_chk_guard", 1, 0)
        ):
            if rd >= 18:
                raise Unsupported("canary pointer destination")
            if not self.img.dylibs or self.img.dylibs[0] != "/usr/lib/libSystem.B.dylib":
                raise Unsupported("stack canary provider")
            regs[rd] = GuardPointer()
        elif w in (0x0F01E400, 0x6F00E400, 0x2F07E7C0):
            # MOVI V0.8B,#0x20 or MOVI V0.2D,#0
            regs["v0"] = num(
                {0x0F01E400: 0x2020202020202020, 0x6F00E400: 0, 0x2F07E7C0: 0xFFFFFFFFFFFFFF00}[w], 128
            )
        elif w & 0xFFC00000 in (0xFD400000, 0x3DC00000) and isinstance(base, int):
            n = 8 if (w >> 30 & 3) == 3 else 16
            if rd >= 8:
                raise Unsupported("vector callee-saved register")
            regs[f"v{rd}"] = num(int.from_bytes(self.img.read(base + imm * n, n), "little"), 128)
        elif w & 0xFFC00000 in (0xFD000000, 0x3D800000) and isinstance(base, StackPointer):
            n = 8 if (w >> 30 & 3) == 3 else 16
            val = regs.get(f"v{rd}")
            if val is None:
                raise Unsupported("unknown SIMD register")
            stack_write(self.t, regs, base.offset + imm * n, n * 8, self.t.resize(val, n * 8))
        elif w & 0xFFE00C00 in (0xFC000000, 0x3C800000) and isinstance(base, StackPointer):
            n = 8 if w >> 30 == 3 else 16
            val = regs.get(f"v{rd}")
            if val is None:
                raise Unsupported("uninitialized SIMD spill")
            stack_write(
                self.t, regs, base.offset + signed(w >> 12 & 511, 9), n * 8, self.t.resize(val, n * 8)
            )
        elif w & 0xFF800000 == 0xAD000000 and isinstance(base, (int, StackPointer)):
            off = signed(w >> 15 & 127, 7) * 16
            if rd >= 8 or pair >= 8 or rd == pair and w >> 22 & 1:
                raise Unsupported("SIMD pair registers")
            for j, r in enumerate((rd, pair)):
                key = f"v{r}"
                if w >> 22 & 1 and isinstance(base, int):
                    regs[key] = num(int.from_bytes(self.img.read(base + off + 16 * j, 16), "little"), 128)
                elif not w >> 22 & 1 and isinstance(base, StackPointer) and key in regs:
                    stack_write(self.t, regs, base.offset + off + 16 * j, 128, regs[key])
                else:
                    raise Unsupported("SIMD pair address")
        elif isinstance(base, int) and w & 0xFFE00C00 == 0xF8400000:
            put(rd, num(int.from_bytes(self.img.read(base + signed(w >> 12 & 511, 9), 8), "little"), 64))
        else:
            return False
        return True

    def invoke(self, dest, regs, get):
        if dest not in self.entries or -3 not in regs:
            raise Unsupported("call without a certified dependency")
        name, fn = self.entries[dest]
        if fn["effects"]:
            raise Unsupported("callee external effects")
        self.used.add(name)
        self.invocations += 1
        invocation = self.invocations
        frame = len(regs[-3])
        terms = self.t
        guard = boolean(True)
        regions = []
        values = {}
        register = 0

        def need(cond):
            nonlocal guard
            guard = terms.both(guard, cond)

        def region(ptr, size, align, writable):
            if isinstance(ptr, int) and not writable and ptr % align == 0:
                seg = self.img._segment_named("__TEXT")
                if not seg[1] <= ptr <= seg[1] + seg[4]:
                    raise Unsupported("invalid immutable region")
                need(terms.op(size, "<=", num(seg[1] + seg[4] - ptr, 64)))
                return
            if not isinstance(ptr, StackPointer) or ptr.offset % align or not 0 <= ptr.offset <= frame:
                raise Unsupported("call requires aligned private storage")
            start = ptr.offset
            need(terms.op(size, "<=", num(frame - start, 64)))
            for other, count, mut in regions:
                if mut or writable:
                    if start == other:
                        need(
                            terms.either(
                                terms.op(size, "==", num(0, 64)), terms.op(count, "==", num(0, 64))
                            )
                        )
                    elif start < other:
                        need(
                            terms.either(
                                terms.op(count, "==", num(0, 64)),
                                terms.op(size, "<=", num(other - start, 64)),
                            )
                        )
                    else:
                        need(
                            terms.either(
                                terms.op(size, "==", num(0, 64)),
                                terms.op(count, "<=", num(start - other, 64)),
                            )
                        )
            regions.append((start, size, writable))

        def bits(ptr, offset, n):
            if isinstance(ptr, StackPointer):
                return stack_read(terms, regs, ptr.offset + offset, n * 8)
            if isinstance(ptr, int):
                return num(int.from_bytes(self.img.read(ptr + offset, n), "little"), n * 8)
            raise Unsupported("object not readable")

        def check_fields(ptr, layout):
            for off, n, limit in layout.checks:
                v = bits(ptr, off, n)
                if not isinstance(v, Term):
                    raise Unsupported("non-scalar aggregate field")
                need(terms.op(v, "<", num(limit, n * 8)))

        for p in fn["params"]:
            mode, loc = p["mode"], p["local"]
            if mode == "Ghost":
                continue
            if register >= 8:
                raise Unsupported("stack argument")
            ty = fn["locals"][loc]["ty"]
            ptr = regs.get(register)
            if isinstance(ty, dict) and "Slice" in ty:
                if (
                    ty["Slice"] != {"Int": "U8"}
                    or mode not in ("Ref", "RefMut")
                    or not isinstance(ptr, StackPointer)
                ):
                    raise Unsupported("closed slice descriptor")
                region(ptr, num(16, 64), 8, False)
                data = stack_read(terms, regs, ptr.offset, 64)
                size = stack_read(terms, regs, ptr.offset + 8, 64)
                if not isinstance(size, Term):
                    raise Unsupported("non-numeric slice length")
                region(data, size, 1, mode == "RefMut")
                values[loc] = Slice(size, mode == "RefMut")
                register += 1
                continue
            layout = abi_layout(self.core, ty)
            if mode in ("Ref", "RefMut") or (mode == "Value" and layout.size > 16):
                region(ptr, num(layout.size, 64), layout.alignment, mode != "Ref")
                check_fields(ptr, layout)
                register += 1
                continue
            if mode != "Value":
                raise Unsupported("closed argument mode")
            if ty == "Bool" or (isinstance(ty, dict) and ("Int" in ty or "Enum" in ty)):
                raw = get(register, 64)
                width = 1 if ty == "Bool" else layout.size * 8
                val = terms.resize(raw, width)
                if width < 32:
                    need(narrow_argument_domain(terms, raw, val))
                if isinstance(ty, dict) and "Enum" in ty:
                    need(terms.op(val, "<", num(layout.checks[0][2], width)))
                values[loc] = val
                register += 1
                continue
            nregs = (layout.size + 7) // 8
            if register + nregs > 8 or nregs not in (1, 2):
                raise Unsupported("split register aggregate")
            for offset, size, count in layout.checks:
                pos = offset % 8
                if pos + size > 8:
                    raise Unsupported("unpacked argument")
                word = get(register + offset // 8, 64)
                v = terms.bind(f"BitVec.extractLsb' {pos * 8} {size * 8} {word.name}", size * 8)
                need(terms.op(v, "<", num(count, size * 8)))
            register += nregs
        if fn["requires"]:
            guard = contract_domain(fn, terms, values, guard)
        result = abi_layout(self.core, fn["ret"])
        if result.size > 16:
            region(regs.get(8), num(result.size, 64), result.alignment, True)

        cells = list(regs[-3])
        for start, count, mutable in regions:
            if not mutable:
                continue
            stop = frame if count.literal is None else min(frame, start + count.literal)
            for j in range(start, stop):
                changed = terms.op(num(j - start, 64), "<", count)
                if changed.literal == 1:
                    # A reused result slot may previously have held spilled pointers.
                    cells[j] = terms.var(f"call{invocation}byte{j}", 8)
                elif isinstance(cells[j], PointerByte):
                    need(terms.no(changed))
                else:
                    cells[j] = terms.select(changed, terms.var(f"call{invocation}byte{j}", 8), cells[j])
        regs[-3] = tuple(cells)
        for i in range(18):
            regs[i] = terms.var(f"call{invocation}reg{i}", 64)
        regs[30] = Saved(-1)
        for key in list(regs):
            if isinstance(key, str) and key.startswith("v"):
                del regs[key]
        return guard


def closed_theorem(terms, name, claim):
    # Only the dependency closure of the normal-return obligation appears in
    # the theorem. This keeps untouched large stack frames and discarded call
    # scratch out of the kernel binder list without restricting any input.
    token = re.compile(r"\b[A-Za-z_][A-Za-z_0-9]*\b")
    needed = set(token.findall(claim.name))
    live = []
    for value, definition in reversed(terms.lines):
        if value.name in needed:
            live.append((value, definition))
            needed.update(token.findall(definition))
    proof = Terms()
    proof.lines = list(reversed(live))
    proof.vars = {key: width for key, width in terms.vars.items() if key in needed}
    return proof.theorem(name, claim, "first | rfl | (simp +zetaDelta <;> grind)")


def run(image, core, out, available_names, names=CASES, call_model=ClosedCalls):
    """The caller must have replayed the capability-free, total source certificate."""
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    parts = [
        "import Lean",
        "import Std.Tactic",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 2000000",
    ]
    for fid, (addr, data) in image.core_entries(core).items():
        f = core["fns"][fid]
        name = f["name"]["module"] + "::" + f["name"]["name"]
        if name not in names:
            continue
        if f["ret"] != "Unit" or f["effects"] or f["requires"] or f["params"]:
            raise Unsupported("closed no-effect Unit signature required")
        t = Terms()
        t.concrete_stack = True
        calls = call_model(core, image, t, available_names)
        paths, excluded = execute(data, {}, t, boolean(True), 1, True, addr, image, calls=calls)
        if not paths:
            raise Unsupported(f"{name} has no supported return: {excluded}")
        goal, _ = t.outcomes(paths, 1)
        theorem = closed_theorem(t, f"unit{fid}", goal)
        parts.append(theorem)
        parts.append(
            f"run_cmd do\n  for ax in ← Lean.collectAxioms `unit{fid} do\n"
            '    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"'
        )
        rows.append(
            {
                "id": fid,
                "name": name,
                "address": addr,
                "machine_sha256": hashlib.sha256(data).hexdigest(),
                "proof": "Lean kernel, certified total callees and arbitrary caller-clobbered registers",
                "requires_entries": sorted(calls.used),
                "domain": "closed capability-free Unit with valid Darwin stack and stable process canary",
                "excluded_paths": excluded,
            }
        )
    if names != {row["name"] for row in rows}:
        raise Unsupported("missing closed Unit candidate")
    file = out / "ClosedNativeCandidate.lean"
    file.write_text("\n".join(parts) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-R",
            str(out),
            "-o",
            str(file.with_suffix(".olean")),
            "-DwarningAsError=true",
            str(file),
        ],
        env=env,
        cwd=FORMAL,
        check=True,
    )
    subprocess.run(["lake", "env", "leanchecker", "ClosedNativeCandidate"], env=env, cwd=FORMAL, check=True)
    return rows


def check_mutations(image, core):
    with tempfile.TemporaryDirectory(prefix="closed-native-negatives-") as folder:
        root = Path(folder)
        candidate = root / "invalid.dylib"
        for i, (case, data) in enumerate(image.controls("closed", image.entry_metadata(core))):
            candidate.write_bytes(data)
            try:
                run(Image(candidate), core, root / str(i), CONTRACTS, {case["name"]})
            except Unsupported as error:
                print("Rejected", case["label"], str(error), flush=True)
            except subprocess.CalledProcessError as error:
                if error.returncode != 1 or "lean" not in error.cmd:
                    raise
                print("Rejected", case["label"], "(unprovable universal obligation)", flush=True)
            else:
                raise ValueError("accepted " + case["label"])


def observe_effects(mode, imagefile, corefile, names, available, out, record):
    """Supply linked symbolic observations for Makoto's selected closed fixtures."""
    import package_closed
    from core_binding import encoded

    image = Image(imagefile)
    core = json.loads(Path(corefile).read_bytes())
    selected = set(json.loads(Path(names).read_bytes()))
    loans = set(json.loads(Path(available).read_bytes()))
    if mode == "literals":
        class WithCache(package_closed.PackageCalls):
            helper_total = True

        rows = run(image, core, Path(out) / "closed", loans, selected, WithCache)
        controls = package_closed.reject_bad_loans(image, core, literals_only=True)
        result = dict(closed=rows, controls=controls)
    elif mode == "units":
        result = run(image, core, Path(out) / "units", loans, selected, package_closed.PackageCalls)
        result.append(package_closed.text_fixture(image, core, Path(out), loans, release=True))
    else:
        raise ValueError("unknown closed observation")
    Path(record).write_bytes(encoded(result))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe-checked"]:
        binary, source, dest, names, record = map(Path, sys.argv[2:])
        rows = run(Image(binary), json.loads(source.read_bytes()), dest, set(json.loads(names.read_bytes())))
        record.write_text(json.dumps(rows, separators=(",", ":")))
        sys.exit(0)
    if sys.argv[1:] == ["--effect-catalog"]:
        from package_closed import NAMES
        json.dump(sorted(CASES | NAMES), sys.stdout)
        sys.exit(0)
    if sys.argv[1:2] == ["--observe-effects"]:
        observe_effects(*sys.argv[2:])
        sys.exit(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--object", type=Path, required=True)
    parser.add_argument("--mutations", action="store_true", required=True)
    args = parser.parse_args()
    check_mutations(Image(args.object), json.loads(args.core.read_bytes()))
