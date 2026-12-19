"""Static diagnostics for the textual AIR emitted by Apple's metal-opt.

Count each directly reachable function definition once, regardless of call
frequency or loop trip count. These are IR properties. They do not measure
physical spills, registers, memory traffic or execution time.
"""

from pathlib import Path
import re
import subprocess


_NAME = r'(?:"(?:\\.|[^"\\])*"|[-a-zA-Z$._0-9]+)'
_HEADER = re.compile(r"^define\b[^@\n]*@(" + _NAME + r")\s*\(")
_CALLEE = re.compile(r"@(" + _NAME + r")\s*\(")
_INSTRUCTION = re.compile(r"(?:(%" + _NAME + r")\s*=\s*)?"
                          r"(?:(?:tail|musttail|notail)\s+)?([a-z]+)\b")
_EFFECTS = frozenset("ret br switch indirectbr invoke callbr resume catchret "
                     "cleanupret unreachable store fence call".split())
_VECTOR = re.compile(r"<\s*[0-9]+\s+x\s+")
_ALLOC = re.compile(r"alloca\s+((?:\[\d+\s+x\s+)+)"
                    r"(?:(?:<(\d+)\s+x\s+)?(i1|i8|i16|i32|i64|half|float|double)>?)"
                    r"\]+(?:,\s+i\d+\s+([^,\s]+))?(?=,|$)")
_BYTES = {"i1": 1, "i8": 1, "i16": 2, "i32": 4, "i64": 8, "half": 2, "float": 4, "double": 8}


def _array_bytes(line):
    """Return the payload size of fixed numeric arrays, or None if unknown."""
    match = _ALLOC.search(line)
    if not match:
        return None
    shape, lanes, element, repeat = match.groups()
    if repeat is not None and not repeat.isdecimal():
        return None
    size = _BYTES[element] * int(lanes or 1) * int(repeat or 1)
    for extent in re.findall(r"\d+", shape):
        size *= int(extent)
    return size


def _definitions(text):
    functions = {}
    current = None
    for raw in text.splitlines():
        # metal-opt prints one definition header per line, labels at block
        # boundaries and multiline switch tables. Keep only instructions.
        line = raw.strip()
        if current is None:
            header = _HEADER.match(line)
            if header:
                current = header[1].strip('"')
                if current in functions:
                    raise ValueError(f"duplicate AIR definition {current}")
                functions[current] = []
            continue
        if line == "}":
            current = None
            continue
        if not line or line.startswith(";") or line.endswith(":"):
            continue
        if ";" in line:
            line = re.sub(r'("(?:\\.|[^"\\])*")|;.*$', r"\1", line).rstrip()
        inst = _INSTRUCTION.match(line)
        if inst and (inst[1] or inst[2] in _EFFECTS) and not line.endswith(":"):
            functions[current].append((inst[2], line))
    if current is not None:
        raise ValueError(f"unterminated AIR definition {current}")
    return functions


def analyze(text, entry):
    """Summarize one AIR entry and direct callees, excluding declarations.

    loop_edges counts instructions with llvm.loop metadata. vector_ops counts
    instructions mentioning a fixed vector type. private_array_bytes sums the
    element payload of statically sized numeric array allocas in the default
    address space, excluding alignment padding. Indirect calls and unsupported
    array shapes are reported separately.
    """
    bodies = _definitions(text)
    if not bodies.get(entry):
        raise ValueError(f"missing or empty AIR definition {entry}")
    stats = dict(instructions=0, loop_edges=0, private_array_bytes=0, loads=0,
                 stores=0, vector_ops=0, reachable_functions=0,
                 unknown_array_allocations=0, indirect_calls=0)
    pending, visited = [entry], set()
    while pending:
        name = pending.pop()
        if name in visited or name not in bodies:
            continue
        visited.add(name)
        for op, line in bodies[name]:
            stats["instructions"] += 1
            stats["loop_edges"] += "!llvm.loop " in line
            stats["vector_ops"] += bool(_VECTOR.search(line))
            if op in ("load", "store"):
                stats[op + "s"] += 1
            elif op == "alloca" and "[" in line and not re.search(r"addrspace\([1-9]\d*\)", line):
                size = _array_bytes(line)
                if size is None:
                    stats["unknown_array_allocations"] += 1
                else:
                    stats["private_array_bytes"] += size
            elif op in ("call", "invoke", "callbr"):
                callee = _CALLEE.search(line)
                if callee:
                    pending.append(callee[1].strip('"'))
                else:
                    stats["indirect_calls"] += 1
    stats["reachable_functions"] = len(visited)
    return stats


def inspect(path, entry):
    """Disassemble an AIR object without dispatching any GPU work."""
    ir = subprocess.check_output(
        ["xcrun", "-sdk", "macosx", "metal-opt", "-S", "-o", "-", Path(path).resolve()],
        text=True)
    return analyze(ir, entry)
