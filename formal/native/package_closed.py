"""Defined returns of zero-argument codec fixtures with private mutable buffers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from core_arm import run as execute, signed
from core_binding import encoded, run_checker
from core_closed import ClosedCalls, FORMAL, run as closed_run
from core_expr import Term, Terms, Unsupported, boolean, num
from core_binding import formatter_cache
from macho import Image, proof_inventory, require
from core_stack import StackPointer, stack_read, stack_write

NAMES = {
    "collections::empty_and_multi_element_sequences", "collections::map_entry_boundaries",
    "payload::byte_and_string_payloads", "payload::fixed_byte_arrays",
    "payload::option_result_and_field_boundaries", "payload::backpatch_nested_derived_fields",
    "literal::literal_roundtrip_and_capacity", "literal::literal_spelling_and_invalid_text",
}


class PackageCalls(ClosedCalls):
    helper_total = False

    def __init__(self, core, img, terms, available):
        super().__init__(core, img, terms, available)
        self.cache_symbol = formatter_cache(core) if self.helper_total else None
        self.cache_entry = img.address(self.cache_symbol) if self.cache_symbol else None
        self.canonical_bytes = set()

    def step(self, word, regs, get, put):
        rd, rn = word & 31, (word >> 5) & 31
        imm = (word >> 10) & 4095
        base = StackPointer(0) if rn == 31 else regs.get(rn)
        key = f"v{rd}"
        if -3 in regs and isinstance(base, StackPointer):
            if word & 0xffc00000 == 0x3dc00000 and rd < 8:  # LDR Qt,[Xn,#imm*16]
                regs[key] = stack_read(self.t,regs,base.offset + imm*16,128)
                return True
            if word & 0xffe00c00 == 0x38c00000:  # LDURSB Wt,[Xn,#simm9]
                off = signed((word >> 12) & 511,9)
                byte = stack_read(self.t,regs,base.offset+off,8)
                put(rd,self.t.extend(byte,32,signed=True))
                return True
            scaled = word & 0xFFC00000 == 0xBD000000
            unscaled = word & 0xFFE00C00 == 0xBC000000
            if scaled or unscaled:
                if rd >= 8 or key not in regs:
                    raise Unsupported("uncertified SIMD scalar store")
                delta = imm * 4 if scaled else signed((word >> 12) & 511, 9)
                stack_write(self.t, regs, base.offset + delta, 32, self.t.resize(regs[key], 32))
                return True
        if word & 0xFFC00000 == 0x6D000000 and isinstance(base, StackPointer):
            # STP Dt,Dt2,[Xn,#simm7*8]
            rt2 = (word >> 10) & 31
            offset = base.offset + 8 * signed((word >> 15) & 127, 7)
            for i, reg in enumerate((rd, rt2)):
                if reg >= 8 or f"v{reg}" not in regs:
                    raise Unsupported("uncertified SIMD pair store")
                val = self.t.resize(regs[f"v{reg}"], 64)
                stack_write(self.t, regs, offset + 8*i, 64, val)
            return True
        # MOVI Vd.16B,#imm8. Q=1, op=0, cmode=1110, fixed mode.
        if word & 0xBFF8FC00 == 0x0F00E400 and rd < 8:
            value = (((word >> 16) & 7) << 5) | ((word >> 5) & 31)
            regs[key] = num(int.from_bytes(bytes([value]) * (16 if word >> 30 & 1 else 8), "little"), 128)
            return True
        return super().step(word, regs, get, put)

    def invoke(self, dest, regs, get):
        if dest == self.cache_entry:
            return self.cached_format(regs, get)
        saved = regs.copy()
        name = self.entries.get(dest, (None, None))[0]
        guard = super().invoke(dest, regs, get)
        if guard.literal == 0 or name not in ("payload::get_span", "payload::put_span"):
            return guard

        def scalar(value):
            if not isinstance(value, Term) or value.literal is None:
                raise Unsupported("fixture needs a concrete size or scalar")
            return value.literal

        def descriptor(reg):
            descriptor = saved[reg].offset
            p = stack_read(self.t, saved, descriptor, 64)
            if not isinstance(p, StackPointer):
                raise Unsupported("fixture codec data outside private frame")
            size = scalar(stack_read(self.t, saved, descriptor + 8, 64))
            if not 0 <= p.offset <= len(saved[-3]) - size:
                raise Unsupported("invalid fixture descriptor bounds")
            return p.offset, size

        if not isinstance(saved[1], Term) or saved[1].literal is None:
            return guard
        base, size = descriptor(0)
        at = scalar(saved[1])
        if name == "payload::put_span":
            src, count = descriptor(3)
            compact = scalar(saved[2])
            prefix = count.to_bytes(8, "little")
            if compact:
                width = max(1, (count.bit_length() + 6) // 7)
                prefix = bytes(((count >> (7*j)) & 127) | (128 if j+1 < width else 0) for j in range(width))
            end = at + len(prefix) + count
            ok = end <= size
            memory = list(saved[-3])
            if ok:
                memory[base+at:base+end] = [num(b, 8) for b in prefix] + list(saved[-3][src:src+count])
            regs[-3] = tuple(memory)
            # The proved put_span paths explicitly define all of X0/X1.
            regs[0], regs[1] = num(int(ok), 64), num(end if ok else 0, 64)
            return guard

        if any(not isinstance(saved[r], Term) or saved[r].literal is None for r in (2, 3)):
            return guard
        end = scalar(saved[2])
        compact = scalar(saved[3])
        head = saved[-3][base+at:base+min(size, end, at+(10 if compact else 8))]
        if any(not isinstance(b, Term) or b.literal is None for b in head):
            return guard
        first = last = 0
        ok = False
        if at < end <= size:
            if compact:
                count = 0
                for j in range(min(10, end-at)):
                    b = scalar(saved[-3][base+at+j])
                    count |= (b & 127) << (7*j)
                    if b < 128:
                        first = at + j + 1
                        ok = (j == 0 or b != 0) and count < (1 << 64)
                        break
            elif at + 8 <= end:
                count = int.from_bytes(bytes(scalar(b) for b in saved[-3][base+at:base+at+8]), "little")
                first, ok = at+8, True
            if ok:
                last = first + count
                ok = last <= end
        slot = saved[8].offset
        # CollectionCases also proves zero fields on None. Leave ABI padding arbitrary.
        for off, width, value in ((0, 8, int(ok)), (8, 64, first if ok else 0), (16, 64, last if ok else 0)):
            stack_write(self.t, regs, slot+off, width, num(value, width))
        return guard

    def cached_format(self, regs, get):
        # The checked helper extends the ordinary literal::format ABI with
        # two disjoint, private, read/write (ready, value) byte records.
        public = next((addr for addr, (name, _) in self.entries.items() if name == "literal::format"), None)
        if public is None or -3 not in regs:
            raise Unsupported("missing verified cached literal formatter")
        frame = len(regs[-3])
        cache = []
        loans = []
        for reg in range(3):
            desc = regs.get(reg)
            if not isinstance(desc, StackPointer):
                raise Unsupported("nonprivate format descriptor")
            data, size = stack_read(self.t, regs, desc.offset, 64), stack_read(self.t, regs, desc.offset+8, 64)
            if not isinstance(data, StackPointer) or not isinstance(size, Term) or size.literal is None:
                raise Unsupported("unbounded fixture data loan")
            loans.extend(((desc.offset, 16), (data.offset, size.literal)))
        guard = None
        for reg in (3, 4):
            p = regs.get(reg)
            if not isinstance(p, StackPointer) or not 0 <= p.offset <= frame-2:
                raise Unsupported("literal cache outside live stack")
            if any(n and not (p.offset+2 <= start or start+n <= p.offset) for start, n in loans):
                raise Unsupported("literal cache overlaps another live loan")
            loans.append((p.offset, 2))
            cache.append(p.offset)
            for j in (0,1):
                b = stack_read(self.t, regs, p.offset+j, 8)
                ok = boolean(True) if b in self.canonical_bytes else self.t.op(b, "<=", num(1,8))
                guard = ok if guard is None else self.t.both(guard, ok)
        guard = self.t.both(guard, super().invoke(public, regs, get))
        for p in cache:
            for j in (0,1):
                fresh = self.t.var(f"cache{self.invocations}at{p}byte{j}", 1)
                value = self.t.resize(fresh, 8)
                self.canonical_bytes.add(value)  # zero-extension of a single bit
                stack_write(self.t, regs, p+j, 8, value)
        return guard


def add(image, core, work, results):
    available = {row["name"] for group in results.values() for row in group}
    cache = [row for group in results.values() for row in group
             if row["name"]=="literal::format" and row.get("cache_helper_total") is True]
    require(cache, "closed literal fixture needs the cache-hit and cache-miss helper proof")
    class WithCache(PackageCalls):
        helper_total = True
    rows = closed_run(image, core, work/"package-closed", available, names=NAMES, call_model=WithCache)
    results["package-closed"] = [*rows, text_fixture(image, core, work, available)]


def text_stack(routine, image, imports, probes, *, release=False, declaration=None):
    """Bind Flow's imports and the actual fetched words to the native stack checker."""
    import struct
    from native_suite import linked_address

    probe = routine.base + 0x20
    slot, guard = linked_address(routine, 0x18, 16), linked_address(routine, 0x2c, 8)
    # Independently bind the memcpy byte count to the imported ABI and keep
    # the precise instruction diagnostic used by the domain controls.
    routine.fixed(0xac, [0x529fffe2])  # MOV W2, #65535
    copy = linked_address(routine, 0xb0)
    require(probe in probes and image.bind_names.get(slot) == ("___chkstk_darwin", 1, 0),
            "unbound large frame probe")
    require(image.bind_names.get(guard) == ("___stack_chk_guard", 1, 0), "unbound guard")
    require(imports.get(copy) == "_memcpy", "large fixture copy provider")
    data = dict(base=routine.base, release=release, probe=probe, probe_slot=slot,
                guard_slot=guard, memcpy=copy)
    mode = "--prefix"
    if declaration is not None:
        failure = linked_address(routine, 4*len(routine.words)-4)
        require(imports.get(failure) == "___stack_chk_fail", "unexpected epilogue")
        data.update(failure=failure, function={key: declaration[key] for key in ("ret", "params", "requires", "effects")})
        mode = "--closed"
    code = struct.pack(f"<{len(routine.words)}I", *routine.words)
    template = Path(__file__).resolve().parent / "release/text_loans/initial.lean.inc"
    return json.loads(run_checker("release/text_loans", [mode], [encoded(data), code], trailing=[template]))


def closed_text(image, core, available, calls_model, *, release=False):
    """Execute the suffix independently, with uninitialized stack bytes still poisoned."""
    from core_closed import closed_theorem
    from core_stack import Saved
    from macho import linkage
    from utf8 import Routine

    name = "text::owns_validated_bytes_and_preserves_failures"
    i, = [i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module": "text", "name": name.split("::")[1]}]
    address, data = image.core_entries(core)[i]
    imports, probes = linkage(image)
    plan = text_stack(Routine(address, data), image, imports, probes,
                      release=release, declaration=core["fns"][i])
    text, temp, frame = plan["text"], plan["temp"], plan["frame"]
    save, capacity, restore = plan["save"], plan["capacity"], plan["restore"]
    fp = frame + 32

    class Calls(calls_model):
        def step(self, word, regs, get, put):
            # The linked epilogue was checked above. No other instruction in
            # the suffix may begin or enter its restoration sequence.
            k = regs.get("_restoreIndex", 0)
            if word == restore[0] or k:
                if k >= len(restore) or word != restore[k]:
                    raise Unsupported("unexpected stack restore")
                if k == 0 and len(regs[-3]) != frame + save:
                    raise Unsupported("wrong stack size at return")
                if k >= 2:
                    a, b, off = ((29, 30, 32), (20, 19, 16), (22, 21, 0))[k-2]
                    for index, reg in enumerate((a,b)):
                        regs[reg] = stack_read(self.t, regs, frame+off+8*index,64)
                if k == len(restore)-1:
                    if any(regs[j] != Saved(j) for j in range(19,31)):
                        raise Unsupported("ABI restoration changed an incoming register")
                    del regs[-3]
                    del regs["_restoreIndex"]
                else:
                    regs["_restoreIndex"] = k+1
                return True
            return super().step(word, regs, get, put)

    t = Terms()
    t.concrete_stack = True
    # None poisons any unaccounted read; it cannot silently supply a value.
    cells = [None]*(frame+save)
    cells[temp:temp+capacity] = cells[text:text+capacity] = [num(0, 8)]*capacity
    regs = {-3:tuple(cells), **{j:Saved(j) for j in range(19,31)}}
    for j, off in ((22,0), (21,8), (20,16), (19,24), (29,32), (30,40)):
        stack_write(t, regs, frame+off, 64, regs[j])
    stack_write(t, regs, fp-40, 64, t.var("processCanary",64))
    regs[19], regs[21], regs[29], regs[30] = StackPointer(text+capacity), StackPointer(text), StackPointer(fp), Saved(-1)
    calls = Calls(core, image, t, available)
    paths, bad = execute(data[0xb4:], regs, t, boolean(True), 1, True, address+0xb4, image, calls=calls)
    require(paths, f"no returning Text path: {bad}")
    claim, _ = t.outcomes(paths, 1)
    row = {key: plan[key] for key in ("machine_sha256", "proof", "domain")}
    row.update(id=i, name=name, address=address, requires_entries=sorted(calls.used), excluded_paths=bad)
    return row, plan["theorem"] + closed_theorem(t, "textFixture", claim)


def text_fixture(image, core, work, available, *, release=False):
    row, theorem = closed_text(image, core, available, PackageCalls, release=release)
    folder = (work/"closed-text-fixture").resolve()
    folder.mkdir(parents=True,exist_ok=True)
    src = folder/"ClosedTextFixture.lean"
    src.write_text("import Lean\nimport Std.Tactic\nimport TextObject\nset_option linter.unusedVariables false\n" + theorem +
                   '\nrun_cmd do\n  for a in ← Lean.collectAxioms `textFixture do\n'
                   '    unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a}"\n')
    here=Path(__file__).resolve().parent
    env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(folder),str(FORMAL/".lake/build/lib/lean"))))
    for module in ("TextCopy", "TextObject"):
        subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(here),"-o",str(folder/(module+".olean")),
                        str(here/(module+".lean"))],cwd=FORMAL,env=env,check=True)
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(folder),"-o",
                    str(src.with_suffix(".olean")),str(src)], cwd=FORMAL,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","ClosedTextFixture"],cwd=FORMAL,env=env,check=True)
    return row


def _reject_identities(image, core, metadata):
    good, *changes = json.loads(run_checker("image_controls", ["identities"], [metadata, image.data]))
    _, calls = proof_inventory(image, core, good)
    run_checker("image_controls", ["calls"], [encoded(calls)])
    for key, changed in changes:
        try:
            proof_inventory(image, core, changed)
        except ValueError as error:
            if str(error) not in ("invalid proof identity or dependency",
                                  "circular or ungrounded proof dependencies"):
                raise
            continue
        raise ValueError(f"proof identity accepted altered {key}")
    return len(changes)


def reject_bad_loans(image, core, *, literals_only=False):
    """Send Makoto's edited images to the same independent symbolic executors."""
    from macho import linkage
    from utf8 import Routine

    class Cached(PackageCalls):
        helper_total = True

    metadata = encoded(image.entry_metadata(core))
    controls = 0 if literals_only else _reject_identities(image, core, metadata)
    mode = "literals" if literals_only else "plan"
    plan = json.loads(run_checker("image_controls", [mode], [metadata]))
    with TemporaryDirectory(prefix="closed-loan-control-") as folder:
        file = Path(folder) / "mutant.dylib"
        for edit in plan["edits"]:
            file.write_bytes(run_checker("image_controls", ["edit"], [metadata, image.data],
                                         trailing=[str(edit["index"])]))
            changed = Image(file)
            addr, data = changed.core_entries(core)[edit["id"]]
            if edit["text"]:
                imports, probes = linkage(changed)
                try:
                    text_stack(Routine(addr, data), changed, imports, probes)
                except ValueError:
                    continue
                raise ValueError("accepted " + edit["label"])
            terms = Terms()
            terms.concrete_stack = True
            calls = Cached(core, changed, terms, set(plan["available"]))
            paths, _ = execute(data, {}, terms, boolean(True), 1, True, addr, changed, calls=calls)
            require(not paths, "accepted " + edit["label"])
    return len(plan["edits"]) + controls


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=reject_bad_loans.__doc__)
    parser.add_argument("--mutations", action="store_true", required=True)
    parser.add_argument("image", type=Path)
    parser.add_argument("core", type=Path)
    args = parser.parse_args()
    count = reject_bad_loans(Image(args.image), json.loads(args.core.read_bytes()))
    print(f"{count} closed-proof and identity mutations rejected.")
