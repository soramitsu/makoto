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
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import isa_crosscheck as cross, vector_sail
    from .path_evidence import check, read_regular
else:
    import isa_crosscheck as cross
    import vector_sail
    from path_evidence import check, read_regular

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

CHECKER = "reconciliation/hidden_graph"
CHAINS = tuple(row["chain"] for row in vector_sail.qualify_collected.IMAGES)
BASE = 0x100174000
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
    check(sha256(image).hexdigest() in CHAINS, "unrecognized chain")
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
        sites.append((BASE+offset, word))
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


def _guard_rows(body, tag):
    """Tokenize the generated C guards shared with sail_correspondence."""
    word = re.search(r"(z\w+) = zmergez3var.ztup1;", body)
    if not word:
        return [tag, 0, []]
    symbols = {word[1]: 0}

    def key(name):
        return symbols.setdefault(name, len(symbols))

    rows = []
    for line in body[word.end():].splitlines():
        line = line.strip()
        if not line or line in ("{", "}") or line.startswith(("bool ", "uint64_t ", "RECREATE(", "CONVERT_OF(")):
            continue
        if m := SLICE.fullmatch(line):
            rows.append([1, key(m[1]), key(m[3]), int(m[2]), int(m[4])])
        elif m := EQUAL.fullmatch(line):
            rows.append([2, key(m[1]), key(m[2]), int(m[3], 0), 0])
        elif m := IF.fullmatch(line):
            rows.append([3, key(m[1]), 0, 0, 0])
        elif m := FALSE.fullmatch(line):
            rows.append([4, key(m[1]), 0, 0, 0])
        elif m := MOVE.fullmatch(line):
            rows.append([5, key(m[1]), key(m[2]), 0, 0])
        elif m := re.fullmatch(r"(z\w+) = lt\(zSEE, z\w+\);", line):
            rows.append([6, key(m[1]), 0, 0, 0])
        elif m := GUARD.fullmatch(line):
            rows.append([7, key(m[1]), 0, 0, 0])
            break
        elif line.startswith("__label__ "):
            rows.append([8, 0, 0, 0, 0])
            break
        else:
            rows.append([9, line])
            break
    return [tag, len(symbols), rows]


def guard_mask(body, tag):
    cases = encoded([_guard_rows(body, tag)])
    result, = json.loads(run_checker(CHECKER, ["guards"], [cases]))
    return tuple(result)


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
            patterns[calls[0]] = _guard_rows(clause[:see.start()], tag)
            leaves.add(calls[0])
        check(leaves == {k for k in edges[fn.decode()] if k.startswith("zdecode_")},
              "unclassified C decode edge")
    check(len(patterns) == 2812, "incomplete generated decoder")
    masks = json.loads(run_checker(CHECKER, ["guards"], [encoded(list(patterns.values()))]))
    return {name: (mask, word, patterns[name][0]) for name, (mask, word) in zip(patterns, masks, strict=True)}


def selected_patterns(patterns, sail, sites):
    """Compare the 1036 ordinary A64 clauses to Sail and retain all overlaps."""
    clauses = cross.sail_query("table", sail)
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
    """Independent dispatch classification for hidden_dispatch.rows."""
    return ((fn == "z__TryDecodeExecute" and name in A32) or
            (fn.startswith("z__DecodeA64_") and name.startswith("zdecode_") and name not in dispatch))


def chunks(numbers, width, limit):
    return json.loads(run_checker(CHECKER, ["chunks"], [encoded([numbers, width, limit])]))


def _network(mode, edges, refs, registers, roots=(), dispatch=(), retained=(), narrow=(), broad=()):
    """Only assign dense transport IDs. The checker derives classes and keys."""
    names = sorted(edges)
    fn = {name: i for i, name in enumerate(names)}
    reg = {name: i for i, name in enumerate(registers)}

    def pairs(mapping, target):
        return [[fn[f], target[item]] for f, items in mapping.items() for item in sorted(items)]

    def ids(items):
        return sorted(fn[name] for name in items)

    data = encoded([names, len(reg), pairs(edges, fn), pairs(refs, reg), ids(roots),
                    ids(set(dispatch) & fn.keys()), sorted(reg[r] for r in retained),
                    ids(narrow), ids(broad)])
    return names, json.loads(run_checker(CHECKER, [mode], [data]))


def export_graph(registers, edges, refs, narrow, broad, retained, decoders):
    check(broad <= edges.keys() and narrow <= edges.keys(), "incorrect reachability partition")
    names, graph = _network("inventory", edges, refs, registers, dispatch=decoders,
                            retained=retained, narrow=narrow, broad=broad)
    graph["functions"] = dict(zip(names, graph["functions"], strict=True))
    return graph


def graph_source(report):
    graph = report["graph"]
    columns = [graph[key] for key in ("root", "ordinary", "gated", "refs")]
    return run_checker(CHECKER, ["graph"], [encoded(columns)])


def closure(edges, refs, roots, dispatch=None):
    registers = sorted({r for rs in refs.values() for r in rs})
    mode = "broad" if dispatch is None else "narrow"
    names, (seen, used) = _network(mode, edges, refs, registers, roots, dispatch or ())
    return {names[i] for i in seen}, {registers[i] for i in used}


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
    check(sha256(source).hexdigest() == cross.SAIL_SHA256, "wrong Sail decoder")
    code = read_regular(image, 1 << 20, "invalid measured link")
    sites = dispatch_sites(code, segments)
    result = analyze(src, source, sites)
    check(sha256(lean_source(result)).hexdigest() == REGISTERS_SHA and
          sha256(graph_source(result)).hexdigest() == GRAPH_SHA, "different hidden-state projection")
    return dict(result, snapshot=vector_sail.SNAPSHOT, model=vector_sail.MODEL,
                sail=cross.SAIL_SHA256, image=sha256(code).hexdigest(), pc_sha256=TRACE,
                scope="conservative source identifier closure under generated C reference assumptions")


def lean_source(report):
    columns = [report[key] for key in
               ("registers", "sites", "support", "excluded", "support_all", "excluded_all")]
    return run_checker(CHECKER, ["registers"], [encoded(columns)])


def _diagnostic(f, *args):
    try:
        f(*args)
    except ValueError as error:
        return str(error)
    return ""


def _source_observations():
    """Exercise the source extractor without a pinned snapshot."""
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"model"
        path.write_bytes(b"changed")
        changed = _diagnostic(audit, path, None, None, None)
    partial = _diagnostic(declarations, b"// register SEE\nsail_int zSEE;\n")
    index = _diagnostic(boundaries, b"unit zstep_model(void)\n{\n}\n")
    body = b"zstart(zvisible);"
    source = (body+b"void helper(void) { touch(&zoutside); }\n"
              b"void model_init(void) {\n  init(&zalias);\n}\n"
              b"void model_fini(void) {\n}\n")
    _, refs, escaped, extra = identifiers(source, {b"zstart": (0, len(body))},
                                          {b"zvisible": "V", b"zoutside": "O", b"zalias": "A"})
    rows = encoded([changed, partial, index, sorted(refs["zstart"]), sorted(escaped), sorted(extra)])
    return int(run_checker(CHECKER, ["observations"], [rows]))


def _control_program(work, snapshot, runtime, gmp, cached_object):
    vector_sail.prepare(snapshot, runtime, work)
    model = (work/"armv9.c").read_bytes()
    for decl in (b"struct zEDSCR_Type {uint64_t zbits;};", b"struct zEDSCR_Type z_EDSCR;",
                 b"uint64_t zTPIDR_EL0;", b"bool zHalted(unit);"):
        check(decl in model, "different control declaration")
    (work/"controls.c").write_bytes((Path(__file__).parent/"hidden_graph/controls.c").read_bytes())
    flags = ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG"]
    if cached_object:
        data = read_regular(cached_object, 80_000_000, "invalid generated model object")
        check(sha256(data).hexdigest() == "3ce897f413404b580ddac980f4cca91d20a02844a4e4c1e732bcde0dccd21f1f",
              "wrong model object")
        (work/"armv9.o").write_bytes(data)
    else:
        subprocess.run(flags+["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=work, check=True)
    subprocess.run(flags+["-O2", "-o", "controls", "controls.c", "armv9.o",
                          *(k for k in vector_sail.LIB if k.endswith(".c")), "-L", str(gmp.resolve()/"lib"),
                          "-lgmp", "-lz"], cwd=work, check=True)
    return work/"controls"


def _live_controls(snapshot, runtime, gmp, image, cached_object):
    if __package__:
        from . import vector_segments as seg
    else:
        import vector_segments as seg
    sail = vector_sail
    code = read_regular(image, 1 << 20, "invalid chain")
    check(sha256(code).hexdigest() == CHAINS[0], "wrong caller image")
    first = seg.opening()
    pc = first.registers["pc"]
    address = pc-seg.BASE
    check(code[address:address+4] == bytes.fromhex("ff8300d1"), "wrong first instruction")
    ce = seg.ce
    desc = b"".join(ce.pack(ce.ROWS, p, ce.ROWS) for p in ce.BASES)
    spans = seg.install(0, first, [(ce.CAPTURE, ce.pack(ce.HEADER)), (ce.HEADER, desc), (seg.BASE, code)], ())
    reads = [(p, len(b)) for p, b in spans]

    def response(steps, result, memory):
        return b"".join((sail.pack(0x5341494c, steps, result["pc"]),
                         sail.pack(*(result[k] for k in sail.SCALAR)),
                         *(result[k].to_bytes(16, "little") for k in sail.Q), *memory))

    observations = [response(1, first.registers, [data for _, data in spans])]
    with TemporaryDirectory(prefix="sail-registers-") as tmp:
        prog = _control_program(Path(tmp), snapshot, runtime, gmp, cached_object)
        for mode, bound in json.loads(run_checker(CHECKER, ["plan"], [])):
            with sail.running(prog) as machine:
                machine.p.stdin.write(sail.pack(mode))
                observations.append(response(*machine.run(pc, seg.ENTRY, bound, first.registers, spans, reads)))
    caller = run_checker(CHECKER, ["trials"], observations).decode()
    return dict(steps=96, caller_sha256=caller, model=sail.MODEL, tpidr_el0="all bits flipped",
                boot_pc=hex(pc), next_pc=hex(pc+4), halted_pc=hex(pc), debug_status=0x13,
                scope="single-step debug halt outside the enabled profile and first caller segment")


def _controls():
    parser = argparse.ArgumentParser(description="Check generated C observations and optional live debug controls")
    parser.add_argument("--controls", action="store_true", required=True)
    for key in ("snapshot", "runtime", "gmp", "image", "cached-object"):
        parser.add_argument("--"+key, type=Path)
    inputs = vars(parser.parse_args())
    del inputs["controls"]
    result = dict(observations=_source_observations())
    if any(inputs.values()):
        if not all(inputs[key] for key in ("snapshot", "runtime", "gmp", "image")):
            parser.error("expected --snapshot, --runtime, --gmp and --image")
        result = _live_controls(**inputs)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    if "--controls" in sys.argv[1:]:
        _controls()
        sys.exit(0)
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
