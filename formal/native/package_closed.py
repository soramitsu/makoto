"""Defined returns of zero-argument codec fixtures with private mutable buffers."""
import argparse
import json
import os
import sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from core_arm import run as execute, signed
from core_binding import encoded, run_checker
from core_closed import ClosedCalls, FORMAL, abi_layout, closed_theorem, run as closed_run
from core_expr import Term, Terms, Unsupported, boolean, num
from core_binding import formatter_cache
from macho import Image, proof_inventory, require, words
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

    def linked_address(offset, register=None):
        packet = dict(pc=routine.base + offset, code=[routine.get(offset)])
        if register is not None:
            packet["reg"] = register
            packet["code"].append(routine.get(offset + 4))
        mode = "call" if register is None else "got"
        return int(run_checker("text_object", [mode], [encoded(packet)]))

    probe = routine.base + 0x20
    slot, guard = linked_address(0x18, 16), linked_address(0x2c, 8)
    # Independently bind the memcpy byte count to the imported ABI and keep
    # the precise instruction diagnostic used by the domain controls.
    routine.fixed(0xac, [0x529fffe2])  # MOV W2, #65535
    copy = linked_address(0xb0)
    require(probe in probes and image.bind_names.get(slot) == ("___chkstk_darwin", 1, 0),
            "unbound large frame probe")
    require(image.bind_names.get(guard) == ("___stack_chk_guard", 1, 0), "unbound guard")
    require(imports.get(copy) == "_memcpy", "large fixture copy provider")
    data = dict(base=routine.base, release=release, probe=probe, probe_slot=slot,
                guard_slot=guard, memcpy=copy)
    mode = "--prefix"
    if declaration is not None:
        failure = linked_address(4*len(routine.words)-4)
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


class FixtureDomains(PackageCalls):
    """Expose the fetched instruction to the independent closed fixture evaluator."""
    helper_total = True

    def __init__(self, core, image, terms, available, address, raw):
        super().__init__(core, image, terms, available)
        self.start, self.code = address, words(raw)
        self.calls = {}

    def step(self, word, regs, get, put):
        self.instruction = word
        return super().step(word, regs, get, put)

    def site(self, dest):
        # Guard and progress observers need the exact PC before invocation.
        word = self.instruction
        require(word >> 26 == 37, "fixture handoff is not a BL instruction")
        pc = dest - 4 * signed(word % 2**26, 26)
        index = (pc - self.start) // 4
        require(pc % 4 == 0 and 0 <= index < len(self.code) and self.code[index] == word,
                "fixture call does not resolve to this callee")
        return pc

    def invoke(self, dest, regs, get):
        condition = super().invoke(dest, regs, get)
        self.calls.setdefault((self.instruction, dest), []).append(condition)
        return condition


class ChangedSlot(Exception):
    """Stop the independent evaluator at the altered indirect return."""


class UnitObserver(FixtureDomains):
    """Capture fetch ancestry and ABI arguments from the forked evaluator."""
    def __init__(self, core, image, t, names, start, raw, stop=None):
        super().__init__(core, image, t, names, start, raw)
        self.steps, self.visits, self.loans = [], {}, {}
        self.stop = stop

    def step(self, word, regs, get, put):
        rn = word >> 5 & 31
        base = StackPointer(0) if rn == 31 else regs.get(rn)
        # Forks copy regs. Each child refers to the exact preceding fetch.
        self.steps.append([regs.get("guardStep", 0), word, len(regs.get(-3, ())),
                           base.offset if isinstance(base, StackPointer) else None])
        regs["guardStep"] = len(self.steps)
        return super().step(word, regs, get, put)

    def invoke(self, dest, regs, get):
        pc = self.site(dest)
        cache = dest == self.cache_entry
        callee = dest
        if cache:
            callee, = [a for a, (name, _) in self.entries.items() if name == "literal::format"]
        name, fn = self.entries[callee]
        self.visits.setdefault((pc, dest), []).append([regs["guardStep"], len(regs[-3])])
        loans = self.loans.setdefault((pc, dest), set())

        def add(pointer, size, label):
            require(isinstance(pointer, StackPointer), "mutable loan lacks a private stack base")
            if (pc, label) == self.stop:
                raise ChangedSlot(pointer.offset, size)
            loans.add((label, pointer.offset, size))

        reg = 0
        for param in fn["params"]:
            mode, index = param["mode"], param["local"]
            if mode == "Ghost":
                continue
            ty = fn["locals"][index]["ty"]
            if isinstance(ty, dict) and "Slice" in ty:
                if mode == "RefMut":
                    desc = regs[reg].offset
                    size = stack_read(self.t, regs, desc+8, 64).literal
                    require(isinstance(size, int), "unbounded mutable slice")
                    add(stack_read(self.t, regs, desc, 64), size, f"X{reg} mutable slice")
                else:
                    require(mode == "Ref", "unexpected slice ABI")
                reg += 1
            else:
                layout = abi_layout(self.core, ty)
                if mode == "RefMut" or mode == "Value" and layout.size > 16:
                    add(regs[reg], layout.size, f"X{reg} writable object")
                reg += 1 if mode != "Value" or layout.size > 16 else (layout.size+7)//8
        result = abi_layout(self.core, fn["ret"])
        if result.size > 16:
            add(regs[8], result.size, "X8 indirect result")
        if cache:
            for r in (3, 4):
                add(regs[r], 2, f"X{r} literal cache")
        return super().invoke(dest, regs, get)


def unit_steps(image, core, names, base, raw, stop=None):
    t = Terms()
    t.concrete_stack = True
    observer = UnitObserver(core, image, t, names, base, raw, stop)
    paths, excluded = execute(raw, {}, t, boolean(True), 1, True, base, image, calls=observer)
    require(paths and not excluded, f"incomplete fixture execution: {excluded}")
    total, _ = t.outcomes(paths, 1)
    return observer, closed_theorem(t, f"complete{base}", total)


def observe_guard_units(image, core, request, changed=False):
    """Observe the requested Core executions and the stop reached by the X8 edit."""
    names = {"::".join(fn["name"][k] for k in ("module", "name")) for fn in core["fns"]}
    if changed:
        header, raw = request.split(b"\n", 1)
        start, pc = json.loads(header)
        try:
            unit_steps(image, core, names, start, raw, (pc, "X8 indirect result"))
        except ChangedSlot as stop:
            return stop.args
        raise ValueError("missing hidden-return control")

    observations = []
    entries = image.core_entries(core)
    for fid, start in json.loads(request):
        base, raw = entries[fid]
        require(start == base, "fixture starts at another PC")
        trace, whole = unit_steps(image, core, names, base, raw)
        calls = [[pc, dest, trace.entries[dest][0] if dest != trace.cache_entry else trace.cache_symbol,
                  trace.visits[pc, dest], sorted(loans)] for (pc, dest), loans in sorted(trace.loans.items())]
        observations.append([base, trace.steps, calls, whole])
    return observations


def literal_observations(image, core):
    """Expose registers and stack cells before each transfer to the fixture proof generator."""
    from core_stack import PointerByte

    class StackTrace(FixtureDomains):
        def invoke(self, dest, regs, get):
            def slot(value):
                return value.offset if isinstance(value, StackPointer) else None

            def cell(byte):
                if isinstance(byte, Term):
                    return byte.literal
                if isinstance(byte, PointerByte) and isinstance(byte.value, StackPointer):
                    return [byte.value.offset, byte.index]
                return False

            cached = dest == self.cache_entry
            self.frames.append(dict(pc=self.site(dest), target=dest, cache=cached,
                                    callee=self.cache_symbol if cached else self.entries[dest][0],
                                    pointers=[slot(regs.get(i)) for i in range(9)],
                                    x1=getattr(regs.get(1), "literal", None),
                                    cells=[cell(v) for v in regs[-3]]))
            return super().invoke(dest, regs, get)

    names = {'::'.join(fn['name'][k] for k in ('module', 'name')) for fn in core['fns']}
    frames, bodies = [], bytearray()
    for fid, (pc, body) in image.core_entries(core).items():
        fn = core['fns'][fid]
        if fn['name']['module'] != 'literal' or not fn['test']:
            continue
        terms = Terms()
        terms.concrete_stack = True
        trace = StackTrace(core, image, terms, names, pc, body)
        trace.frames = []
        paths, excluded = execute(body, {}, terms, boolean(True), 1, True, pc, image, calls=trace)
        bodies.extend(body)
        frames.append(dict(fid=fid, start=pc, end=len(bodies), paths=len(paths), excluded=len(excluded),
                           frames=trace.frames, **{k: fn[k] for k in ('name','ret','params','requires','effects')}))
    return frames, bodies


def closed_observations(image, core):
    from core_closed import CASES

    selected = CASES | NAMES
    entries = image.core_entries(core)
    names = {i: "{module}::{name}".format(**core["fns"][i]["name"]) for i in entries}
    targets = {pc: image.function(pc)[0] for pc in image.starts}
    targets.update({pc: names[i] for i, (pc, _) in entries.items()})
    fixtures, code = [], bytearray()
    for fid, (base, body) in entries.items():
        if names[fid] not in selected:
            continue
        fn = core["fns"][fid]
        terms = Terms()
        terms.concrete_stack = True
        calls = FixtureDomains(core, image, terms, set(names.values()), base, body)
        paths, excluded = execute(body, {}, terms, boolean(True), 1, True, base, image, calls=calls)
        total, _ = terms.outcomes(paths, 1)
        observed = []
        for (word, dest), guards in calls.calls.items():
            claim = boolean(True)
            for guard in guards:
                claim = terms.both(claim, guard)
            observed.append([word, dest, claim.name])
        code.extend(body)
        fixtures.append([names[fid], base, len(code), fid, fn["ret"], fn["effects"], fn["params"],
                         fn["requires"], len(paths), len(excluded), total.name, list(terms.vars.items()),
                         [[v.name, v.width, expr] for v, expr in terms.lines], observed])
    doc = dict(selected=sorted(selected), fixtures=fixtures,
               targets=[[pc, name, pc in image.starts] for pc, name in sorted(targets.items())],
               controls=reject_bad_loans(image, core, literals_only=True))
    return doc, code


TEXT_FIXTURE = "text::owns_validated_bytes_and_preserves_failures"


def text_observations(image, core, *, visit=None):
    """Observe the two closed routines through the independent ARM evaluator."""
    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (core["fns"][i], pc, raw)
               for i, (pc, raw) in image.core_entries(core).items()}
    short, base, raw = entries["payload::byte_and_string_payloads"]
    writer, write, _ = entries["text::write"]
    validator, utf, _ = entries["simdutf8::valid_utf8"]
    _, start, code = entries[TEXT_FIXTURE]

    def signature(fn):
        return dict(modes=[a["mode"] for a in fn["params"]], ret=fn["ret"], requires=fn["requires"], effects=fn["effects"])

    def integer(x):
        return x.literal if isinstance(x, Term) else None

    def pointer(x):
        require(isinstance(x, StackPointer), "non-private stack reference")
        return x.offset

    def initialized(cells):
        return all(isinstance(x, Term) and x.width == 8 for x in cells)

    def project(mode, observations, body):
        return json.loads(run_checker("release/text_loans", [mode], [encoded(observations), body]))

    terms = Terms()
    terms.concrete_stack = True
    if visit is not None:
        # Reachability is checked by executing the inverted branch, without
        # imposing the original guard shape on the modified instruction.
        class Witness(PackageCalls):
            hits = 0

            def step(self, word, regs, get, put):
                Witness.hits += int(word == visit)
                return super().step(word, regs, get, put)
        execute(raw, {}, terms, boolean(True), 1, True, base, image, calls=Witness(core, image, terms, entries))
        return Witness.hits

    types = [writer["locals"][arg["local"]]["ty"] for arg in writer["params"]]
    abi = dict(base=base, utf=utf, short=signature(short), writer=signature(writer), validator=signature(validator),
               types=types, size=abi_layout(core, types[-1]).size if types else None)
    spec = project("--setup", abi, raw)
    sites, declarations, seen = {}, [], []

    class TextCalls(PackageCalls):
        def step(self, word, regs, get, put):
            self.word = word
            return super().step(word, regs, get, put)

        def invoke(self, dest, regs, get):
            pc = dest - 4*signed(self.word % 2**26, 26)
            desc = pointer(regs[0])
            data = pointer(stack_read(self.t, regs, desc, 64))
            size = integer(stack_read(self.t, regs, desc+8, 64))
            begin, arg = integer(get(1, 64)), integer(get(2, 64))
            cells = regs[-3]
            obs = dict(base=start, utf=utf, write=write, pc=pc, word=self.word, dest=dest, descriptor=desc, data=data,
                       frame=len(cells), bytes=size, start=begin, arg=arg)
            if dest == utf:
                obs["octets"] = [integer(b) for b in cells[data+begin:data+arg]] if None not in (begin, arg) else []
            elif dest == write:
                obj = pointer(regs[3])
                prefix = cells[obj:obj+65535]
                valid = len(prefix) == 65535 and initialized(prefix)
                obs.update(text=obj, initialized=valid, octets=[integer(b) for b in prefix[:2]],
                           output=size is not None and initialized(cells[data:data+size]),
                           used=integer(stack_read(self.t, regs, obj+65536, 64)) if valid else None)
            row = project("--loan", obs, code)
            require(sites.setdefault(pc, row) == row, "unresolved Text handoff")
            guard = super().invoke(dest, regs, get)
            declarations.append(closed_theorem(self.t, f"arguments{pc}", guard))
            if dest == utf:
                regs[0] = num(int(row["returns"]), 64)
            return guard

    class ShortCalls(PackageCalls):
        def step(self, word, regs, get, put):
            if word == spec["compare"]:
                seen.append((get(8, 64), get(11, 64)))
            require(word != spec["word"], "short buffer reached UTF-8 validation")
            return super().step(word, regs, get, put)

    text, proof = closed_text(image, core, entries.keys(), TextCalls, release=True)
    require(not text["excluded_paths"], "incomplete closed Text proof")
    declarations.append(proof)
    paths, bad = execute(raw, {}, terms, boolean(True), 1, True, base, image,
                         calls=ShortCalls(core, image, terms, entries.keys()))
    require(paths and not bad and seen, "unaccounted short fixture path")
    total, _ = terms.outcomes(paths, 1)
    declarations.append(closed_theorem(terms, "shortReturns", total))
    for i, (length, left) in enumerate(seen):
        declarations.append(closed_theorem(terms, f"shortCompared{i}", terms.op(length, ">", left)))
    spec["site"]["unsigned_length_and_room"] = sorted({(integer(n), integer(r)) for n, r in seen})
    return [*sites.values(), spec["site"]], declarations, (base, raw), (start, code, write, utf), spec["word"]


def fixture_trace(mode, binary, source, *paths):
    """Expose the independent executions, leaving the site checks and evidence to Makoto."""
    image = Image(Path(binary))
    core = json.loads(Path(source).read_bytes())
    if mode in ("units", "changed"):
        request, = paths
        result = observe_guard_units(image, core, Path(request).read_bytes(), mode == "changed")
    elif mode in ("literal", "closed"):
        body, = paths
        observe = literal_observations if mode == "literal" else closed_observations
        result, code = observe(image, core)
        Path(body).write_bytes(code)
    elif mode == "text":
        sites, declarations, _, _, forbidden = text_observations(image, core)
        result = dict(sites=sites, declarations=declarations, forbidden=forbidden)
    elif mode == "changes":
        from copy import copy

        word, *changed = paths
        require(len(changed) == 4, "missing Text fixture control")
        diagnostics = []
        for path in changed:
            altered = copy(image)
            altered.data = Path(path).read_bytes()
            if len(diagnostics) == 3:
                visits = text_observations(altered, core, visit=int(word))
                result = dict(diagnostics=diagnostics, visited=visits)
                break
            try:
                text_observations(altered, core)
            except ValueError as exc:
                diagnostics.append(str(exc))
            else:
                raise ValueError("fixture mutation survived")
    else:
        raise ValueError("unknown fixture trace")
    sys.stdout.buffer.write(encoded(result))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe-checked"]:
        binary, source, work, inputs, record = map(Path, sys.argv[2:])
        results = json.loads(inputs.read_bytes())
        add(Image(binary), json.loads(source.read_bytes()), work, results)
        record.write_text(json.dumps(results["package-closed"], separators=(",", ":")))
        sys.exit(0)
    if sys.argv[1:2] == ["--fixture-trace"]:
        fixture_trace(*sys.argv[2:])
        sys.exit(0)
    parser = argparse.ArgumentParser(description=reject_bad_loans.__doc__)
    parser.add_argument("--mutations", action="store_true", required=True)
    parser.add_argument("image", type=Path)
    parser.add_argument("core", type=Path)
    args = parser.parse_args()
    count = reject_bad_loans(Image(args.image), json.loads(args.core.read_bytes()))
    print(f"{count} closed-proof and identity mutations rejected.")
