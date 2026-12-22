"""Optional pressure scheduling for Makoto's unrolled Metal helpers.

Only accept runs on fixed private arrays with a verified elementwise body.
Represent scalar results by immutable IDs across calls. Emit every lane
and write back final results once. Always re-profile the compiled program.
"""
from collections import Counter
from dataclasses import dataclass
import re


class Unsupported(ValueError):
    """The generated module is outside this pass's input language."""


def _require(condition):
    if not condition:
        raise Unsupported("expected straight-line independent private array elements")


_HELPER = re.compile(
    r"^static inline __attribute__\(\(always_inline\)\) void (mk_device_\d+)"
    r"\(([^()\n]+)\) \{\n([^{}]+?)^    return;\n\}", re.M)
_ENTRY = re.compile(
    r"^static inline __attribute__\(\(always_inline\)\) uint mk_entry"
    r"\([^()\n]+\) \{\n([^{}]+?)^\}", re.M)


def _rotation(rhs, values):
    names = set(re.findall(r"\bv\d+\b", rhs))
    _require(len(names) == 1 and names <= values)
    value, = names
    expr = rhs.replace(f"({value})", "(@)")
    if expr == "as_type<ulong>(as_type<uint2>(@).yx)":
        return 32, value
    m = re.fullmatch(
        r"as_type<ulong>\(\(as_type<uint2>\(@\)(\.yx)? >> ([1-9]\d?)\)"
        r" \| \(as_type<uint2>\(@\)(\.yx)? << ([1-9]\d?)\)\)", expr)
    _require(m and bool(m[1]) != bool(m[3]) and int(m[2])+int(m[4]) == 32)
    return int(m[2]) + (32 if m[1] else 0), value


def _template(helper, lanes):
    """Verify every repetition uses its current element and no old temporaries."""
    args, readonly = [], set()
    for arg in helper[2].split(", "):
        m = re.fullmatch(r"thread (?:const )?ulong \*(v\d+)", arg)
        _require(m and m[1] not in args)
        args.append(m[1])
        if arg.startswith("thread const "):
            readonly.add(m[1])
    lines = helper[3].splitlines()
    locals_ = {}
    while lines and (m := re.fullmatch(r"    (bool|ulong) (v\d+);", lines[0])):
        _require(m[2] not in locals_ and m[2] not in args)
        locals_[m[2]] = m[1]
        lines.pop(0)
    _require(len(lines) >= 2 and (len(lines)-2) % lanes == 0)
    zero = re.fullmatch(r"    (v\d+) = ulong\(0ul\);", lines[0])
    _require(zero and locals_.get(zero[1]) == "ulong")
    counter = zero[1]
    test = re.fullmatch(rf"    (v\d+) = {counter} < ulong\({lanes}ul\);", lines[1])
    _require(test and locals_.get(test[1]) == "bool")
    block = lines[2:2+(len(lines)-2)//lanes]
    _require(block and block*lanes == lines[2:] and block[-1] == lines[1])
    indices, values, steps = {counter:0}, set(), []
    for line in block[:-1]:
        m = re.fullmatch(r"    (v\d+)(?:\[(v\d+)\])? = (.+);", line)
        _require(m)
        dest, index, rhs = m.groups()
        if index:
            _require(dest in args and dest not in readonly and indices.get(index) == 0 and rhs in values)
            steps.append((dest, "store", rhs))
            continue
        _require(locals_.get(dest) == "ulong")
        if rhs in indices:
            step = indices[rhs]
        elif inc := re.fullmatch(r"(v\d+) \+ ulong\(1ul\)", rhs):
            _require(inc[1] in indices)
            step = indices[inc[1]] + 1
        else:
            step = None
        if step is not None:
            indices[dest] = step
            values.discard(dest)
            continue
        if read := re.fullmatch(r"(v\d+)\[(v\d+)\]", rhs):
            _require(read[1] in args and indices.get(read[2]) == 0)
            steps.append((dest, "load", read[1]))
        elif binary := re.fullmatch(r"(v\d+) ([+^]) (v\d+)", rhs):
            _require({binary[1],binary[3]} <= values)
            steps.append((dest, binary[2], binary[1], binary[3]))
        elif shift := re.fullmatch(r"(v\d+) (>>|<<) uint\((\d+)ul\)", rhs):
            # Unused shift temporaries alongside swizzles. Reject later uses.
            _require(shift[1] in values and int(shift[3]) < 64)
            indices.pop(dest, None)
            values.discard(dest)
            continue
        else:
            steps.append((dest, *_rotation(rhs, values)))
        indices.pop(dest, None)
        values.add(dest)
    _require(indices.get(counter) == 1)
    return args, steps


@dataclass(frozen=True)
class Node:
    expr: str
    inputs: tuple


class Graph:
    """Scalar SSA. The two uint components use Metal's uint2 bit layout."""
    def __init__(self, carry, half, fold=None):
        self.nodes = []
        self.carry = carry
        self.half = half
        self.fold = fold

    def op(self, expr, *inputs):
        self.nodes.append(Node(expr, inputs))
        return len(self.nodes)-1

    def apply(self, op, a, b=None):
        if op == "^":
            return tuple(self.op("{} ^ {}", x, y) for x,y in zip(a,b))
        if op == "+":
            lo = self.op("{} + {}", a[0], b[0])
            if self.fold is None:
                hi = self.op("{} + {}", a[1], b[1])
            if self.carry == "early":
                bit = self.op("uint({} > ~{})", a[0], b[0])
            else:
                bit = self.op("uint({} < {})", lo, b[0] if self.carry == "right" else a[0])
            if self.fold is not None:
                x, y = (a, b) if self.fold == "left" else (b, a)
                partial = self.op("{} + {}", x[1], bit)
                return lo, self.op("{} + {}", partial, y[1])
            return lo, self.op("{} + {}", hi, bit)
        if op >= 32:
            a, op = a[::-1], op-32
        if op == 0:
            return a
        if op == 16 and self.half:
            expr = "as_type<uint>(ushort2(ushort({} >> 16), ushort({})))"
        else:
            expr = f"({{}} >> {op}) | ({{}} << {32-op})"
        return tuple(self.op(expr, *pair) for pair in (a, a[::-1]))


def _build(helper, calls, lanes, carry, half, fold=None):
    args, steps = _template(helper, lanes)
    arrays, outputs = {}, {}
    graph = Graph(carry, half, fold)
    for call in calls:
        _require(len(call) == len(args))
        binding = dict(zip(args, call))
        values = {}
        for target, code, *params in steps:
            if code == "load":
                name = binding[params[0]]
                if name not in arrays:
                    arrays[name] = tuple(graph.op(f"as_type<uint2>({name}[mk_element]).{axis}")
                                         for axis in "xy")
                values[target] = arrays[name]
            elif code == "store":
                name = binding[target]
                outputs[name] = arrays[name] = values[params[0]]
            else:
                values[target] = graph.apply(code, *(values[k] for k in params))
    _require(outputs)
    return graph.nodes, outputs


def order(nodes, roots, window):
    """Schedule backwards from all observable outputs, minimizing live words.

    Only definitions with no remaining uses may move. Earlier ready
    operations can take priority within a bounded distance of the last
    outstanding operation.
    """
    if type(window) is not int or not 1 <= window <= 1024:
        raise ValueError("expected a window of 1 to 1024")
    uses = Counter(i for node in nodes for i in node.inputs)
    ready = set(range(len(nodes))) - uses.keys()
    live, result = set(roots), []
    while ready:
        last = max(ready)
        def cost(i):
            extra = len(set(nodes[i].inputs) - live)
            return extra - (i in live), -i
        i = min((i for i in ready if i > last-window), key=cost)
        ready.remove(i)
        if i in live:
            live.remove(i)
            live.update(nodes[i].inputs)
            result.append(i)
        for dep in nodes[i].inputs:
            uses[dep] -= 1
            if uses[dep] == 0:
                ready.add(dep)
    if live or any(uses.values()):
        raise ValueError("incomplete schedule")
    return result[::-1]


def _reuse(nodes, roots, *, reverse=False):
    """Compare a wrapped sum with the input already needed for longer.

    Either addend gives the same unsigned carry. Measure other uses before
    adding the carry edges so the initial choice cannot influence ranking.
    """
    last = {}
    carry = "uint({} < {})"
    for i, node in enumerate(nodes):
        if node.expr != carry:
            last.update((key, i) for key in node.inputs)
    last.update((key, len(nodes)) for key in roots)
    for i, node in enumerate(nodes):
        if node.expr == carry:
            lo = node.inputs[0]
            operands = nodes[lo].inputs
            _require(nodes[lo].expr == "{} + {}" and node.inputs[1] in operands)
            pick = min if reverse else max
            nodes[i] = Node(carry, (lo, pick(operands, key=last.__getitem__)))


def lower(source, *, window=24, carry="left", half=False, expand=True, fold=None):
    """Lower a verified call run or raise Unsupported. Keep other functions intact."""
    if (carry not in ("left", "right", "early", "reuse", "short") or type(half) is not bool
            or type(expand) is not bool or fold not in (None, "left", "right")):
        raise ValueError("unknown word lowering")
    helpers, entries = list(_HELPER.finditer(source)), list(_ENTRY.finditer(source))
    _require(len(helpers) == len(entries) == 1 and "mk_element" not in source
             and "mk_value" not in source)
    helper, entry = helpers[0], entries[0]
    pattern = rf"^    {helper[1]}\((v\d+(?:, v\d+)*)\);\n"
    matches = list(re.finditer(pattern, entry[1], re.M))
    _require(len(matches) >= 2 and all(a.end() == b.start() for a,b in zip(matches,matches[1:])))
    calls = [m[1].split(", ") for m in matches]
    prefix = entry[1][:matches[0].start()]
    _require(not re.search(r"^\s*#|\b(?:if|for|while|do|switch)\b",prefix,re.M))
    arrays = dict(re.findall(r"^    ulong (v\d+)\[([1-9]\d*)\];$",prefix,re.M))
    names = {k for call in calls for k in call}
    _require(names <= arrays.keys() and len({arrays[k] for k in names}) == 1)
    lanes = int(arrays[calls[0][0]])
    nodes, outputs = _build(helper, calls, lanes, carry, half, fold)
    roots = {i for pair in outputs.values() for i in pair}
    if carry in ("reuse", "short"):
        _reuse(nodes, roots, reverse=carry == "short")
    schedule = order(nodes, roots, window)
    lines = []
    seen = set()
    for i in schedule:
        node = nodes[i]
        _require(seen.issuperset(node.inputs))
        seen.add(i)
        expr = node.expr.format(*(f"mk_value{j}" for j in node.inputs))
        lines.append(f"        const uint mk_value{i} = {expr};")
    _require(roots <= seen)
    for name,(lo,hi) in outputs.items():
        lines.append(f"        {name}[mk_element] = as_type<ulong>(uint2(mk_value{lo}, mk_value{hi}));")
    body = "\n".join(lines) + "\n    }\n"
    if expand:
        # The driver can ignore an unroll request on a large body, leaving
        # dynamic array subscripts and private stack traffic in the shader.
        text = "".join("    {\n"+body.replace("[mk_element]",f"[{j}]") for j in range(lanes))
    else:
        text = ("    #pragma unroll\n"
                f"    for (uint mk_element = 0; mk_element < {lanes}u; ++mk_element) {{\n"+body)
    result = source[:entry.start(1)+matches[0].start()] + text + source[entry.start(1)+matches[-1].end():]
    if len(re.findall(r"\b"+helper[1]+r"\b", result)) == 1:
        result = result.replace(helper[0]+"\n", "", 1)
    return result
