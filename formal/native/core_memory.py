"""Byte-addressable buffers, observable Option fields and the Darwin result ABI."""

from dataclasses import dataclass

from core_expr import Unsupported, num


@dataclass(frozen=True)
class Slice:
    length: object
    mutable: bool
    writes: tuple = ()
    source: str = "initialBytes"

    def read(self, terms, index):
        terms.memory = True
        address = terms.address(index)
        if self.source != "initialBytes":
            terms.extra_memories.add(self.source)
        value = terms.bind(f"{self.source} {address.name}", 8)
        for offset, byte in self.writes:
            value = terms.select(terms.op(index, "==", offset), byte, value)
        return value

    def write(self, index, value):
        if not self.mutable or value.width != 8:
            raise Unsupported("invalid store into input slice")
        return Slice(self.length, True, self.writes + ((index, value),), self.source)


@dataclass(frozen=True)
class DataPointer:
    """Register holding the buffer base plus a modular byte displacement."""

    offset: object


class ResultPointer:
    """Pointer to the caller-supplied disjoint indirect return slot."""


@dataclass(frozen=True)
class Some:
    value: object


@dataclass(frozen=True)
class OptionalInput:
    present: object
    value: object


class StructReturn:
    """Scalar fields of an AAPCS64 indirect aggregate, with unobservable padding."""

    def __init__(self, core, ret):
        fields = core["types"][ret["Struct"]]["Struct"]["fields"]
        self.fields = []
        cursor, alignment = 0, 1
        for field in fields:
            ty = field["ty"]
            if ty == "Bool":
                value_bits = 1
            elif isinstance(ty, dict) and "Enum" in ty:
                value_bits = 32
            elif isinstance(ty, dict) and "Int" in ty:
                integer = ty["Int"]
                if integer == "Usize":
                    value_bits = 64
                elif integer in ("U8", "U16", "U32", "U64", "I8", "I16", "I32", "I64"):
                    value_bits = int(integer[1:])
                else:
                    raise Unsupported("indirect integer field")
            else:
                raise Unsupported("indirect aggregate field")
            size = max(1, value_bits // 8)
            cursor = (cursor + size - 1) // size * size
            self.fields.append((cursor, size, value_bits))
            cursor += size
            alignment = max(alignment, size)
        self.size = (cursor + alignment - 1) // alignment * alignment
        if self.size <= 16 and self.fields != [(0, 8, 64), (8, 8, 64)]:
            raise Unsupported("unsupported register aggregate layout")
        self.width = sum(size * 8 for _, size, _ in self.fields)

    def start(self, terms, regs):
        if self.size <= 16:
            return
        regs[8] = ResultPointer()
        regs[-2] = tuple(terms.var(f"out{j}", 8) for j in range(self.size))

    @staticmethod
    def join(terms, fields):
        value = fields[0]
        for item in fields[1:]:
            value = terms.bind(f"{value.name} ++ {item.name}", value.width + item.width)
        return value

    def source(self, terms, value):
        if not isinstance(value, tuple) or len(value) != len(self.fields):
            raise Unsupported("aggregate field count")
        result = []
        for item, (_, size, bits) in zip(value, self.fields):
            if item.width != bits:
                raise Unsupported("aggregate field type")
            result.append(terms.resize(item, size * 8))
        return self.join(terms, result)

    def native(self, terms, regs, get):
        if self.size <= 16:
            return self.join(terms, [get(0, 64), get(1, 64)])
        return self.slot(terms, regs)

    def slot(self, terms, regs):
        slot = regs[-2]
        return self.join(
            terms, [self.join(terms, list(reversed(slot[off : off + n]))) for off, n, _ in self.fields]
        )


class RecordObservable:
    """Return value and all active fields of a mutable record."""

    def __init__(self, returned, record):
        self.returned = returned
        self.record = record
        self.width = record.width + (returned.width if returned else 0)

    def native(self, terms, regs, get):
        state = self.record.slot(terms, regs)
        if self.returned:
            value = self.returned.native(terms, regs, get)
            return terms.bind(f"{value.name} ++ {state.name}", value.width + state.width)
        return state


class OptionalReturn:
    """A tag byte followed by one or two 64-bit fields, aligned to eight bytes."""

    def __init__(self, core, ret):
        ty = ret["Option"]
        if ty == {"Int": "Usize"}:
            self.fields = 1
        elif isinstance(ty, dict) and "Struct" in ty:
            fs = core["types"][ty["Struct"]]["Struct"]["fields"]
            if len(fs) not in (2, 3) or any(
                f["ty"] not in ({"Int": "Usize"}, {"Int": "U64"}, {"Int": "I64"}) for f in fs
            ):
                raise Unsupported("indirect Option layout")
            self.fields = len(fs)
        else:
            raise Unsupported("Option layout")
        self.width = 8 + 64 * self.fields + 8

    def start(self, terms, regs):
        if self.fields >= 2:
            regs[8] = ResultPointer()
            # Initial slot bytes are arbitrary, including the discriminant.
            regs[-2] = tuple(terms.var(f"out{i}", 8) for i in range((self.fields + 1) * 8))

    def encode(self, terms, tag, fields, memory):
        # The all-address observer establishes pointwise equality of final caller memory.
        value = tag
        missing = terms.op(tag, "==", num(0, 8))
        for field in fields:
            if field.width != 64:
                raise Unsupported("wrong Option payload width")
            field = terms.select(missing, num(0, 64), field)
            value = terms.bind(f"{value.name} ++ {field.name}", value.width + 64)
        at = terms.var("observe", 64)
        byte = memory.read(terms, at)
        return terms.bind(f"{value.name} ++ {byte.name}", value.width + 8)

    def source(self, terms, result, memory):
        if result is None:
            return self.encode(terms, num(0, 8), [num(0, 64)] * self.fields, memory)
        if not isinstance(result, Some):
            raise Unsupported("Core Option result")
        fields = result.value if isinstance(result.value, tuple) else (result.value,)
        if len(fields) != self.fields:
            raise Unsupported("wrong number of Option fields")
        return self.encode(terms, num(1, 8), fields, memory)

    def native(self, terms, regs, get):
        if self.fields == 1:
            return self.encode(terms, get(0, 8), (get(1, 64),), regs[-1])
        slot = regs[-2]
        fields = []
        for off in range(8, (self.fields + 1) * 8, 8):
            value = slot[off + 7]
            for element in reversed(slot[off : off + 7]):
                value = terms.bind(f"{value.name} ++ {element.name}", value.width + 8)
            fields.append(value)
        return self.encode(terms, slot[0], fields, regs[-1])


def store_result(terms, regs, base, offset, value):
    if not isinstance(regs.get(base), ResultPointer):
        raise Unsupported("store outside indirect return slot")
    slot = list(regs[-2])
    if offset < 0 or offset + value.width // 8 > len(slot):
        raise Unsupported("out-of-bounds return slot store")
    for index in range(value.width // 8):
        slot[offset + index] = terms.bind(f"BitVec.extractLsb' {index * 8} 8 {value.name}", 8)
    regs[-2] = tuple(slot)
