"""Private stack bytes, pointer-preserving spills and read-only call summaries."""

from dataclasses import dataclass

from core_expr import Term, Unsupported, num
from core_memory import DataPointer, ResultPointer, Slice, Some, store_result


@dataclass(frozen=True)
class StackPointer:
    offset: int


@dataclass(frozen=True)
class Saved:
    register: int


@dataclass(frozen=True)
class PointerByte:
    value: object
    index: int


def stack_write(terms, regs, off, width, value):
    cells = list(regs[-3])
    if off < 0 or off + width // 8 > len(cells):
        raise Unsupported("out-of-frame stack store")
    if isinstance(value, Term):
        if value.width != width:
            raise Unsupported("stack store width")
        if getattr(terms, "concrete_stack", False) and value.literal is not None:
            cells[off : off + width // 8] = [num(value.literal >> (8 * j), 8) for j in range(width // 8)]
            regs[-3] = tuple(cells)
            return
        parts = tuple(terms.bind(f"BitVec.extractLsb' {8 * i} 8 {value.name}", 8) for i in range(width // 8))
        cells[off : off + width // 8] = parts
        if getattr(terms, "concrete_stack", False):
            # Joining the identical complete sequence of little-endian byte
            # projections reconstructs the original symbolic register.
            if not hasattr(terms, "saved_stack_words"):
                terms.saved_stack_words = {}
            terms.saved_stack_words[parts] = value
    else:
        if width != 64:
            raise Unsupported("partially stored address")
        cells[off : off + 8] = [PointerByte(value, i) for i in range(8)]
    regs[-3] = tuple(cells)


def stack_read(terms, regs, off, width):
    if off < 0 or off + width // 8 > len(regs[-3]):
        raise Unsupported("out-of-frame stack load")
    cells = regs[-3][off : off + width // 8]
    if isinstance(cells[0], PointerByte):
        v = cells[0].value
        if width == 64 and all(c == PointerByte(v, i) for i, c in enumerate(cells)):
            return v
        raise Unsupported("fragmented saved register")
    if any(not isinstance(c, Term) for c in cells):
        raise Unsupported("partially numeric stack load")
    saved = getattr(terms, "saved_stack_words", {}).get(tuple(cells))
    if saved is not None:
        return saved
    if getattr(terms, "concrete_stack", False) and all(cell.literal is not None for cell in cells):
        return num(sum(cell.literal << (8 * j) for j, cell in enumerate(cells)), width)
    v = cells[-1]
    for c in reversed(cells[:-1]):
        v = terms.bind(f"{v.name} ++ {c.name}", v.width + 8)
    return v


class Calls:
    """An arbitrary deterministic result per certified callee and argument tuple."""

    def __init__(self, core, image, terms, names=("read_word",)):
        self.t = terms
        self.names = {}
        self.addresses = {}
        self.results = {}
        self.invocations = 0
        self.source_used = set()
        self.target_used = set()
        for name in names:
            index = next(
                i for i, f in enumerate(core["fns"]) if f["name"] == {"module": "payload", "name": name}
            )
            callee = core["fns"][index]
            write = name in ("put_prefix", "write_wide")
            expected_types = {
                "read_word": [{"Int": "Usize"}] * 3,
                "get_prefix": [{"Int": "Usize"}, {"Int": "Usize"}, "Bool"],
                "put_prefix": [{"Int": "Usize"}, "Bool", {"Int": "U64"}],
                "write_wide": [{"Int": "Usize"}, {"Int": "U64"}, {"Int": "U64"}],
            }[name]
            params = [(p["local"], p["mode"]) for p in callee["params"]]
            types = [local["ty"] for local in callee["locals"][:4]]
            if (
                types != [{"Slice": {"Int": "U8"}}, *expected_types]
                or params != [(0, "RefMut" if write else "Ref"), (1, "Value"), (2, "Value"), (3, "Value")]
                or callee["requires"]
            ):
                raise Unsupported("callee argument types or preconditions")
            expected = callee["ret"].get("Option")
            if write:
                if expected != {"Int": "Usize"}:
                    raise Unsupported("write callee result")
            else:
                if not isinstance(expected, dict) or "Struct" not in expected:
                    raise Unsupported("read callee result")
                fields = core["types"][expected["Struct"]]["Struct"]["fields"]
                if [field["ty"] for field in fields] != [{"Int": "U64"}, {"Int": "Usize"}]:
                    raise Unsupported("read callee result fields")
            self.names[index] = name
            self.addresses[image.symbol(f"_mk_fn{index}")[0]] = index

    def result(self, fid, memory, at, two, three):
        write = self.names[fid] in ("put_prefix", "write_wide")
        if not isinstance(memory, Slice) or memory.mutable != write:
            raise Unsupported("callee buffer mutability")
        key = (fid, memory, at, two, three)
        if key not in self.results:
            i = len(self.results)
            self.results[key] = (
                self.t.var(f"call{i}tag", 1),
                self.t.var(f"call{i}value", 64),
                self.t.var(f"call{i}next", 64),
                Slice(memory.length, True, source=f"call{i}bytes") if write else memory,
            )
        return self.results[key]

    def core_call(self, cid, callees, writes, dst, env, live):
        write = self.names[cid] in ("put_prefix", "write_wide")
        if set(callees) != set(range(4)) or set(writes) != ({0} if write else set()):
            raise Unsupported("Core call signature")
        self.source_used.add(cid)
        tag, val, nxt, mem = self.result(cid, *(callees[i] for i in range(4)))
        paths = []
        for cond, ret in (
            (self.t.truth(tag), Some(nxt if write else (val, nxt))),
            (self.t.no(self.t.truth(tag)), None),
        ):
            after = env.copy()
            after[dst] = ret
            if write:
                after[writes[0]] = mem
            paths.append((after, self.t.both(live, cond)))
        return paths

    def invoke(self, destination, regs, get):
        if destination not in self.addresses or not isinstance(regs.get(0), StackPointer):
            raise Unsupported("unproved call target or ABI")
        fid = self.addresses[destination]
        name = self.names[fid]
        write = name in ("put_prefix", "write_wide")
        self.target_used.add(fid)
        descriptor = regs[0].offset
        ptr = stack_read(self.t, regs, descriptor, 64)
        if not isinstance(ptr, DataPointer) or ptr.offset.literal != 0:
            raise Unsupported("argument points to a different buffer")
        length = stack_read(self.t, regs, descriptor + 8, 64)
        memory = regs[-1]
        self.invocations += 1
        k = self.invocations
        two, three = get(2, 64), get(3, 64)
        same = self.t.op(length, "==", memory.length)
        if name in ("get_prefix", "put_prefix"):
            word = three if name == "get_prefix" else two
            bit = self.t.resize(word, 1)
            same = self.t.both(same, self.t.op(self.t.resize(word, 32), "==", self.t.resize(bit, 32)))
            if write:
                two = bit
            else:
                three = bit
        args = (fid, memory, get(1, 64), two, three)
        if args not in self.results:
            candidates = [k for k in self.results if k[:2] == (fid, memory)]
            if len(candidates) != 1:
                raise Unsupported("no matching Core call on this memory")
            (key,) = candidates
            for a, b in zip(args[2:], key[2:]):
                same = self.t.both(same, self.t.op(a, "==", b))
            args = key
        tag, val, nxt, mem = self.results[args]
        if write:
            regs[-1] = mem
        else:
            target = regs.get(8)
            if isinstance(target, StackPointer):
                ret = target.offset
                if not (descriptor + 16 <= ret or ret + 24 <= descriptor):
                    raise Unsupported("overlapping argument and return slots")

                def store(off, width, value):
                    stack_write(self.t, regs, ret + off, width, value)
            elif isinstance(target, ResultPointer):

                def store(off, width, value):
                    store_result(self.t, regs, 8, off, value)
            else:
                raise Unsupported("callee indirect return slot")
            for j in range(24):
                store(j, 8, self.t.var(f"call{k}padding{j}", 8))
            store(0, 8, self.t.resize(tag, 8))
            for off, field in ((8, val), (16, nxt)):
                raw = self.t.select(self.t.truth(tag), field, self.t.var(f"call{k}inactive{off}", 64))
                store(off, 64, raw)
        for i in range(18):
            regs[i] = self.t.var(f"call{k}clobber{i}", 64)
        if write:
            # The tag occupies the low byte, x1 contains the active payload.
            high = self.t.op(regs[0], "&&&", num(~255, 64))
            regs[0] = self.t.op(high, "|||", self.t.resize(tag, 64))
            regs[1] = self.t.select(self.t.truth(tag), nxt, regs[1])
        regs[30] = Saved(-1)
        for key in (-4, -6, -7):
            regs.pop(key, None)
        return same


def stack_step(w, regs, terms, get, put):
    """Handle the Darwin stack and typed spills in a non-leaf packet reader."""
    rd, rn = w & 31, w >> 5 & 31
    imm = w >> 10 & 4095
    if w & 0xFFC003FF == 0xD10003FF:
        if -3 in regs or not 0 < imm <= 4096 or imm % 16:
            raise Unsupported("unsupported stack allocation")
        regs[-3] = tuple(terms.var(f"stack{j}", 8) for j in range(imm))
        for reg in range(19, 31):
            regs[reg] = Saved(reg)
        return True
    if -3 not in regs:
        return False

    def offset(reg):
        if reg == 31:
            return 0
        val = regs.get(reg)
        return val.offset if isinstance(val, StackPointer) else None

    base = offset(rn)
    if w & 0xFFC003FF == 0x910003FF:
        if imm != len(regs[-3]) or any(regs[r] != Saved(r) for r in range(19, 31)):
            raise Unsupported("unrestored callee-saved register, LR or SP")
        del regs[-3]
        for r in range(19, 31):
            del regs[r]
    elif w & 0xFFC00000 == 0x91000000 and base is not None:
        if rd in (18, 30, 31):
            raise Unsupported("stack pointer destination")
        regs[rd] = StackPointer(base + imm)
    elif (w & 0xFFE0FFE0) == 0xAA0003E0:
        rm = w >> 16 & 31
        if rd in (18, 30, 31) or rm in (18, 30):
            raise Unsupported("saved register move")
        regs[rd] = regs[rm] if rm in regs else get(rm, 64)
    elif w & 0xFFC00000 == 0x3DC00000 and isinstance(regs.get(rn), Slice):
        if imm or rd != 0:
            raise Unsupported("SIMD descriptor read")
        regs.pop(-6, None)
        regs[-4] = (DataPointer(num(0, 64)), regs[rn].length)
    elif w & 0xFFC00000 == 0x3D800000 and base is not None:
        if rd != 0 or -4 not in regs:
            raise Unsupported("uninitialized SIMD descriptor spill")
        off = base + 16 * imm
        for j, v in enumerate(regs[-4]):
            stack_write(terms, regs, off + j * 8, 64, v)
    elif w & 0xFF800000 == 0xA9000000 and base is not None:
        rt2 = w >> 10 & 31
        im7 = w >> 15 & 127
        off = base + (im7 - 128 if im7 >= 64 else im7) * 8
        if w >> 22 & 1:
            if rd == rt2 or rd == 18 or rt2 == 18:
                raise Unsupported("invalid stack pair load")
            for j, r in enumerate((rd, rt2)):
                val = stack_read(terms, regs, off + j * 8, 64)
                if r != 31:
                    regs[r] = val
        else:
            for j, r in enumerate((rd, rt2)):
                stack_write(terms, regs, off + j * 8, 64, regs[r] if r in regs else get(r, 64))
    elif base is not None and (w & 0x3F800000 == 0x39000000 or w & 0x3FA00C00 == 0x38000000):
        n = 1 << (w >> 30)
        if w & 0x3F800000 == 0x39000000:
            off = base + imm * n
        else:
            k = w >> 12 & 511
            off = base + (k - 512 if k >= 256 else k)
        if w >> 22 & 1:
            val = stack_read(terms, regs, off, n * 8)
            if not isinstance(val, Term):
                if n != 8 or rd >= 18:
                    raise Unsupported("stack pointer load register")
                regs[rd] = val
            else:
                put(rd, val)
        else:
            stack_write(terms, regs, off, 8 * n, get(rd, 8 * n))
    else:
        return False
    return True
