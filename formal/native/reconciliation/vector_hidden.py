#!/usr/bin/env python3
"""Bound Sail register references of the pinned generated C step function.

This is a source-level, conservative dependency inventory. The restricted
graph keeps every decoder whose literal bits match any executed opcode, even
if an earlier clause wins. It makes no assumptions about branch outcomes in
the selected instruction bodies, MMU, exception paths, interrupts or PMU.
The separate unrestricted graph does not filter any decoder.

Trust the generated spelling and layout, direct C references, non-escaping
runtime state, disjoint backing storage, faithful translation, and the
absence of undefined behavior. The 1391 register objects are not the entire
C address space. Scratch locations, runtime and memory are separate inputs.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import unpack_from
import sys

if __package__:
    from . import isa_sail, vector_sail, vector_schedule as schedule
    from .path_evidence import check, read_regular
else:
    import isa_sail
    import vector_sail
    import vector_schedule as schedule
    from path_evidence import check, read_regular

TRACE = "e45c62c5aa623a6dc734502082919ff19d0f523e3aa8950922a346ef53d03288"
REGISTERS_SHA = "bd3cc0fadb7d86221c9f093859aaecc31c446f2d8ac79b9d11f7636d5b0cc43d"
GRAPH_SHA = "d284d8555fa3f94a913ad3f7d5231ee551acfa3ebd00c392b93fa8a53b92a3dd"
STEP = "zstep_model"
REGISTER = re.compile(rb"// register (\w+)\n\w+(?: \w+)? (z\w+);")
HEADER = re.compile(rb"(?:static )?(?:struct |enum )?\w+ (z\w+)\([^\n;]*")
IDENT = re.compile(rb"z\w+")
A32 = {"zExecuteA32", "zExecuteT16", "zExecuteT32__1"}


def dispatch_sites(image, segments):
    """Read exactly the successful PC stream, without executing an image."""
    check(sys.byteorder == "little", "little-endian host required")
    check(sha256(image).hexdigest() in schedule.IMAGES, "unrecognized chain")
    trace, visits = sha256(), Counter()
    for i in range(33):
        data = read_regular(segments/str(i)/"pc.bin", 8_000_000, "invalid PC archive")
        check(data and len(data) % 4 == 0, "incomplete PC offset")
        trace.update(data)
        visits.update(memoryview(data).cast("I"))
    check(trace.hexdigest() == TRACE and sum(visits.values()) == 20_069_979,
          "different retail execution")
    sites = []
    for offset in sorted(visits):
        check(offset % 4 == 0 and offset+4 <= len(image), "invalid instruction address")
        word, = unpack_from("<I", image, offset)
        sites.append((schedule.BASE+offset, word))
    check(len(sites) == 971 and len({w for _, w in sites}) == 808, "incomplete PC inventory")
    return sites


def declarations(src):
    names = REGISTER.findall(src)
    check(len(names) == src.count(b"// register ") == 1391, "missing Sail register")
    check(len(set(names)) == len({c for _, c in names}) == len(names), "duplicate Sail register")
    check(all(b"z"+k.replace(b"z", b"zz") == c for k, c in names), "unknown Sail register encoding")
    return {c: k.decode() for k, c in names}


def boundaries(src):
    """Index ordinary generated functions. Keep helpers outside this index."""
    spans, end = {}, 0
    for marker in re.finditer(rb"\)\n\{\n", src):
        start = src.rfind(b"\n", 0, marker.start())+1
        line = src[start:marker.start()]
        signature = HEADER.fullmatch(line)
        if not signature:
            check(line.startswith((b"static ", b"void startup_", b"void finish_",
                                   b"void model_", b"int model_", b"int main(")),
                  "unexpected generated function")
            continue
        name = signature[1]
        check(name not in spans and start >= end, "duplicate or overlapping function")
        end = src.index(b"\n}\n", marker.end()-1)+2
        spans[name] = (start, end)
    check(len(spans) == 14632 and STEP.encode() in spans, "incomplete function index")
    return spans


def identifiers(src, spans, names):
    """Collect all symbol mentions, including shadows and dead statements.

    Keep every register with an explicit address use anywhere, even in
    initialization. Keep helper references outside ordinary functions as
    well. Only the model initializer and finalizer are outside a step.
    """
    fn, registers = spans.keys(), names.keys()
    check(not (fn & registers), "register and function names overlap")
    escaped = set(re.findall(rb"&\s*(z\w+)", src)) & registers
    remaining, end, edges, refs = [], 0, {}, {}
    for name, (start, stop) in spans.items():
        remaining.append(src[end:start])
        identifiers = set(IDENT.findall(src, start, stop))
        edges[name.decode()] = {k.decode() for k in identifiers & fn}
        refs[name.decode()] = {names[k] for k in identifiers & registers}
        end = stop
    remaining.append(src[end:])
    helpers = REGISTER.sub(b"", b"\n".join(remaining))
    for top in (b"void model_init(", b"void model_fini("):
        check(helpers.count(top) == 1, "unexpected model lifetime")
        start = helpers.index(top)
        helpers = helpers[:start]+helpers[helpers.index(b"\n}\n", start)+3:]
    extra = set(IDENT.findall(helpers)) & registers
    return edges, refs, {names[k] for k in escaped}, {names[k] for k in extra}


SLICE = re.compile(r"(z\w+) = \(safe_rshift\(UINT64_MAX, 64 - (\d+)\) & \((z\w+) >> INT64_C\((\d+)\)\)\);")
EQUAL = re.compile(r"(z\w+) = \((z\w+) == UINT64_C\((0[bx][0-9a-fA-F]+|\d+)\)\);")
MOVE = re.compile(r"(z\w+) = (z\w+);")
IF = re.compile(r"if \((z\w+)\) \{")
FALSE = re.compile(r"\} else \{  (z\w+) = false;  \}")
GUARD = re.compile(r"if \(!\((z\w+)\)\) \{")


def guard_mask(body, tag):
    """Necessary literal bits of a generated conjunction, ignoring SEE.

    A false branch assigns false. Thus for the result to be true both the
    condition and the assignment on the taken edge must hold. For clause
    661 the nested extra predicate can only remove matches.
    """
    word = re.search(r"(z\w+) = zmergez3var.ztup1;", body)
    check(word is not None, "missing opcode extraction")
    parts, conditions, stack = {word[1]: (32, 0)}, {}, []
    for line in body[word.end():].splitlines():
        line = line.strip()
        if not line or line in ("{", "}") or line.startswith(("bool ", "uint64_t ", "RECREATE(", "CONVERT_OF(")):
            continue
        if m := SLICE.fullmatch(line):
            width, shift = int(m[2]), int(m[4])
            check(m[3] == word[1] and width > 0 and width+shift <= 32, "wrong C opcode slice")
            parts[m[1]] = width, shift
        elif m := EQUAL.fullmatch(line):
            check(m[2] in parts, "wrong opcode comparison")
            width, shift = parts[m[2]]
            value = int(m[3], 0)
            check(value < 1 << width, "invalid decoder literal")
            conditions[m[1]] = ((1 << width)-1) << shift, value << shift
        elif m := IF.fullmatch(line):
            stack.append(conditions[m[1]])
        elif m := FALSE.fullmatch(line):
            check(stack and m[1] in conditions, "unmatched short circuit")
            left, a = stack.pop()
            right, b = conditions[m[1]]
            check(not (left & right), "overlapping comparisons")
            conditions[m[1]] = left | right, a | b
        elif m := MOVE.fullmatch(line):
            conditions[m[1]] = conditions[m[2]]
        elif m := re.fullmatch(r"(z\w+) = lt\(zSEE, z\w+\);", line):
            conditions[m[1]] = 0, 0
        elif m := GUARD.fullmatch(line):
            check(not stack, "unterminated guard")
            return conditions[m[1]]
        elif tag == 661 and line.startswith("__label__ "):
            check(len(stack) == 1, "unrecognized extra guard")
            return stack[0]
        else:
            raise ValueError("unrecognized C decoder condition "+line)
    raise ValueError("missing decoder condition")


def decoder_patterns(src, spans, edges):
    """Keep a mask for every generated A64 leaf, including extension groups."""
    patterns = {}
    for fn, (start, end) in spans.items():
        if not fn.startswith(b"z__DecodeA64_"):
            continue
        leaves = set()
        body = src[start:end].decode()
        for clause in re.split(r"(?m)^case_\d+: ;\n", body):
            calls = re.findall(r"= (zdecode_\w+)\(", clause)
            if not calls:
                continue
            check(len(calls) == 1 and calls[0] not in patterns, "ambiguous C decoder body")
            see = re.search(r"&zSEE, INT64_C\((\d+)\)", clause)
            check(see is not None and "goto case_" in clause[:see.start()], "missing decode exit")
            tag = int(see[1])
            mask, word = guard_mask(clause[:see.start()], tag)
            patterns[calls[0]] = mask, word, tag
            leaves.add(calls[0])
        check(leaves == {k for k in edges[fn.decode()] if k.startswith("zdecode_")},
              "unclassified C decode edge")
    check(len(patterns) == 2812, "incomplete generated decoder")
    return patterns


def selected_patterns(patterns, sail, sites):
    """Compare the 1036 ordinary A64 clauses to Sail and retain all overlaps."""
    clauses = isa_sail.patterns(sail.decode())
    ordinary = set()
    for mask, value, tag, _, fns in clauses:
        check(len(fns) == 1, "ambiguous ordinary decode")
        name = "zdecode_"+fns[0].replace("z", "zz")
        check(patterns.get(name) == (mask, value, tag), "C and Sail decoder disagree")
        ordinary.add(name)
    check(len(ordinary) == len(clauses) == 1036, "incomplete ordinary A64 decoder")
    words = {word for _, word in sites}
    reached = set()
    for word in words:
        matching = {name for name, (mask, value, _) in patterns.items() if word & mask == value}
        check(matching and matching <= ordinary, "missing or unexpected extension decode")
        reached.update(matching)
    return reached


def gated(fn, name, dispatch):
    return ((fn == "z__TryDecodeExecute" and name in A32) or
            (fn.startswith("z__DecodeA64_") and name.startswith("zdecode_") and name not in dispatch))


def chunks(numbers, width, limit):
    check(all(0 < n < 1 << width for n in numbers), "invalid packed identifier")
    return [hex(sum(n << (j*width) for j, n in enumerate(numbers[i:i+limit])))
            for i in range(0, len(numbers), limit)]


def export_graph(registers, edges, refs, narrow, broad, retained, decoders):
    """Give each graph node a nonzero 16-bit key including its coverage class."""
    check(narrow <= broad <= set(edges), "incorrect reachability partition")
    keys = {}
    for kind, members in ((3, narrow), (2, broad-narrow), (0, set(edges)-broad)):
        for i, name in enumerate(sorted(members), start=1):
            keys[name] = 4*i+kind
    check(len(keys) == len(set(keys.values())) and max(keys.values()) < 65536, "invalid graph IDs")
    calls, cuts = [], []
    readers = {name: set() for name in registers}
    for fn, key in keys.items():
        for name in edges[fn]-{fn}:
            target = cuts if gated(fn, name, decoders) else calls
            target.append((key, keys[name]))
        for reg in refs[fn]:
            readers[reg].add(key)
    for reg in retained:
        readers[reg].add(keys[STEP])
    for ids in readers.values():
        check(len(ids) <= 4096, "excessive register references")
    def pairs(items):
        return chunks([a | b << 16 for a, b in sorted(items)], 32, 256)
    packed = [chunks(sorted(ids), 16, 4096)[0] if ids else "0x0" for ids in readers.values()]
    return dict(functions=keys, root=keys[STEP], ordinary=pairs(calls), gated=pairs(cuts),
                refs=packed, edges=len(calls), disabled=len(cuts),
                references=sum(map(len, readers.values())), max_references=max(map(len, readers.values())))


def graph_source(report):
    graph = report["graph"]
    text = ("import HiddenSupport\n\nnamespace NiuePay.HiddenGraph\n\n"
            f"def root : Nat := {graph['root']}\n\n")
    for name in ("ordinary", "gated", "refs"):
        items = graph[name]
        check(all(re.fullmatch(r"0x[0-9a-f]+", row) for row in items), "invalid graph chunk")
        text += f"def {name} : List Nat :=\n  ["+",\n   ".join(items)+"]\n\n"
    return (text+"end NiuePay.HiddenGraph\n").encode()



def closure(edges, refs, roots, dispatch=None):
    """Follow identifier edges to a fixed point, keeping recursive calls."""
    seen, used, todo = set(), set(), list(roots)
    while todo:
        fn = todo.pop()
        if fn in seen:
            continue
        seen.add(fn)
        used.update(refs[fn])
        for name in edges[fn]:
            if dispatch is not None and gated(fn, name, dispatch):
                continue
            todo.append(name)
    return seen, used


def support_record(registers, used):
    return [i for i, name in enumerate(registers) if name in used]


def analyze(src, sail, sites):
    names = declarations(src)
    spans = boundaries(src)
    edges, refs, escaped, extra = identifiers(src, spans, names)
    patterns = decoder_patterns(src, spans, edges)
    decoders = selected_patterns(patterns, sail, sites)
    check(edges["z__TryDecodeExecute"] >= A32 | {"zExecuteA64"}, "different ISA dispatch")
    broad, unrestricted = closure(edges, refs, [STEP])
    narrow, restricted = closure(edges, refs, [STEP], decoders)
    check(narrow <= broad and restricted <= unrestricted, "non-monotone closure")
    check({f for f in narrow if f.startswith("zdecode_")} == decoders, "unexpected decode path")
    registers = sorted(names.values())
    support = restricted | escaped | extra
    support_all = unrestricted | escaped | extra
    universe = set(registers)
    graph = export_graph(registers, edges, refs, narrow, broad, escaped | extra, decoders)
    return dict(registers=registers, sites=sites, function_count=len(spans), graph=graph,
                unrestricted_functions=len(broad), restricted_functions=len(narrow),
                escaped=sorted(escaped), helper_mentions=sorted(extra),
                c_clauses=len(patterns), ordinary_clauses=1036, decoders=sorted(decoders),
                support=support_record(registers, support),
                excluded=support_record(registers, universe-support),
                support_all=support_record(registers, support_all),
                excluded_all=support_record(registers, universe-support_all))


def audit(snapshot, sail, image, segments):
    data = read_regular(snapshot, 19_000_000, "invalid model snapshot")
    check(sha256(data).hexdigest() == vector_sail.SNAPSHOT, "wrong model snapshot")
    src = gzip.decompress(data)
    check(sha256(src).hexdigest() == vector_sail.MODEL, "wrong generated C")
    source = read_regular(sail, 3 << 20, "invalid Sail decoder")
    check(sha256(source).hexdigest() == isa_sail.SHA256, "wrong Sail decoder")
    code = read_regular(image, 1 << 20, "invalid measured link")
    sites = dispatch_sites(code, segments)
    result = analyze(src, source, sites)
    check(sha256(lean_source(result)).hexdigest() == REGISTERS_SHA and
          sha256(graph_source(result)).hexdigest() == GRAPH_SHA, "different hidden-state projection")
    return dict(result, snapshot=vector_sail.SNAPSHOT, model=vector_sail.MODEL,
                sail=isa_sail.SHA256, image=sha256(code).hexdigest(), pc_sha256=TRACE,
                scope="conservative source identifier closure under generated C reference assumptions")


def lean_source(report):
    registers = report["registers"]
    check(len(registers) == len(set(registers)) == 1391 and registers == sorted(registers)
          and all(re.fullmatch(r"[A-Za-z_]\w*", name, re.ASCII) for name in registers), "wrong register list")
    sites = report["sites"]
    pcs = [pc for pc, _ in sites]
    check(len(pcs) == len(set(pcs)) == 971 and pcs == sorted(pcs)
          and all(type(pc) is int and 0 <= pc < 1 << 64 and pc % 4 == 0 and
                  type(w) is int and 0 <= w < 1 << 32 for pc, w in sites), "wrong sites")

    def mask(suffix):
        included, omitted = report["support"+suffix], report["excluded"+suffix]
        check(sorted(included+omitted) == list(range(len(registers))) and
              all(type(i) is int for i in included+omitted), "incomplete register partition")
        return hex(sum(1 << i for i in included))

    check(set(report["support"]) <= set(report["support_all"]), "inconsistent register sets")
    text = ("import HiddenState\n\nnamespace NiuePay.HiddenRegisters\n\n"
            "def count : Nat := 1391\n"
            "def registers : List String :=\n  ["+",\n   ".join(json.dumps(n) for n in registers)+"]\n\n"
            "def mask : Nat := "+mask("")+"\n"
            "def maskAll : Nat := "+mask("_all")+"\n\n"
            "def support := HiddenState.supported count mask\n"
            "def excluded := HiddenState.excluded count mask\n"
            "def supportAll := HiddenState.supported count maskAll\n"
            "def excludedAll := HiddenState.excluded count maskAll\n\n"
            "def sites : List (Nat × Nat) :=\n  ["+",\n   ".join(
                f"({hex(pc)}, {hex(w)})" for pc, w in sites)+"]\n\n"
            "end NiuePay.HiddenRegisters\n")
    return text.encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("snapshot", "sail", "image", "segments", "output"):
        parser.add_argument("--"+key, type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir()
    result = audit(args.snapshot, args.sail, args.image, args.segments)
    module = lean_source(result)
    result["lean_sha256"] = REGISTERS_SHA
    result["graph_sha256"] = GRAPH_SHA
    (args.output/"HiddenGraph.lean").write_bytes(graph_source(result))
    (args.output/"HiddenRegisters.lean").write_bytes(module)
    (args.output/"registers.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
    print(json.dumps(dict(registers=len(result["registers"]), sites=len(result["sites"]),
                          decoders=len(result["decoders"]), excluded=len(result["excluded"]),
                          excluded_all=len(result["excluded_all"]), lean=result["lean_sha256"])))

