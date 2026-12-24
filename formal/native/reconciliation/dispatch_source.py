"""Read the four scattered Arm instruction decoders, including their final arms."""
from collections import Counter
from dataclasses import dataclass
import re

if __package__:
    from . import sail_preflight as pin
else:
    import sail_preflight as pin

check = pin.check
INSTRUCTIONS = ("src/instrs32.sail", "src/instrs64.sail", "src/instrs64_sve.sail",
                "src/instrs64_sme.sail")
ENTRIES = ("A64", "A32", "T32", "T16")
SPECIAL = ("not_bool((match Slice(__opcode, 0, 5) {\n  [bitone, bitone, _, _, _] => true,\n"
           "  _ => false\n}) : bool) & ")
BITS = {"bitone": "1", "bitzero": "0", "_": "."}
HEAD = re.compile(r"^function clause __Decode(\w+) \(\(pc, \(([^\n]+) as __opcode\)\) if "
                  r"(.*?)SEE < ([0-9]+)\) = \{\n(.*?)\n\}", re.M | re.S)
FIELD = re.compile(r"    let (\w+) = Slice\(__opcode, (\d+), (\d+)\);")
CHECK = re.compile(r"\[__opcode\[(\d+)\]\] != 0b([01])")


@dataclass(frozen=True)
class Row:
    tag: int
    need: list       # offset, width, value. Zero width denotes the complete opcode.
    avoid: list
    nested: bool     # negated match on a slice of the low five bits
    invalid: list    # mismatching any single bit raises after writing SEE
    target: str
    fields: list
    location: str


def tests(bits):
    return [(len(bits)-m.end(), len(m[0]), int(m[0], 2))
            for m in re.finditer("[01]+", bits)]


def vector(s):
    check(s.startswith("[") and s.endswith("]"), "expected Sail vector")
    return "".join(BITS[b.strip()] for b in s[1:-1].split(","))


def pattern(pat, n):
    if pat.startswith("0b"):
        check(re.fullmatch(r"0b[01]+", pat) and len(pat) == n+2, "bad opcode literal")
        return [(0, 0, int(pat, 2))]
    bits = vector(pat)
    check(len(bits) == n, "wrong Sail opcode width")
    return tests(bits)


def selector(pat):
    parts = pat.split(" @ ")
    bits = ""
    if parts[-1] == "(_ : bits(4))":
        check(parts[-3] == "_" and parts[-2] in ("0b0", "0b1"), "unknown interior hole")
        suffix = parts[-2][-1]+"...."
        parts = parts[:-3]
    else:
        check(parts.pop() == "_", "missing selector suffix")
        suffix = ""
    for part in parts:
        if part.startswith("["):
            bits += vector(part)
        elif re.fullmatch("0x[0-9A-F]+", part):
            bits += format(int(part, 16), f"0{4*(len(part)-2)}b")
        else:
            check(re.fullmatch("0b[01]+", part), "invalid selector")
            bits += part[2:]
    check(len(bits)+len(suffix) < 32, "overlapping selector")
    return tests(bits.ljust(32-len(suffix), ".")+suffix)


def location(name, text, pos, literal):
    check(text.startswith(literal, pos), "missing throw")
    line = text.count("\n", 0, pos)+1
    col = pos-1-text.rfind("\n", 0, pos)
    return f"{name}:{line}.{col}-{line}.{col+len(literal)}"


def clause(name, text, m):
    group, pat, guard, num, body = m.groups()
    n = 16 if group == "T16" else 32
    need = pattern(pat, n)
    nested = guard == SPECIAL
    avoid = []
    if guard and not nested:
        eq = re.fullmatch(r"Slice\(__opcode, (\d+), 4\) != 0b1111 & ", guard)
        check(eq and int(eq[1])+4 <= n, "unexpected negative test")
        avoid.append((int(eq[1]), 4, 15))
    lines = body.splitlines()
    check(lines.pop(0) == f"    SEE = {num};", "different SEE write")
    bindings = {}
    while lines and (field := FIELD.fullmatch(lines[0])):
        lines.pop(0)
        var, offset, width = field.groups()
        check(var not in bindings and var not in {"pc", "__opcode", "SEE"} and
              0 < int(width) <= n-int(offset), "invalid or shadowed field")
        bindings[var] = int(offset), int(width)
    invalid, loc = [], ""
    if lines[0].startswith("    if "):
        expr = re.fullmatch(r"    if (.*) then \{", lines.pop(0))[1]
        leaves = list(CHECK.finditer(expr))
        invalid = [(int(b[1]), int(b[2])) for b in leaves]
        check(invalid and all(i < n for i, _ in invalid), "unknown exception predicate")
        tree = leaves[0][0]
        for i, leaf in enumerate(leaves[1:]):
            tree = ("("+tree+")" if i else tree)+" | "+leaf[0]
        literal = "throw(Error_ConstrainedUnpredictable())"
        check(tree == expr and lines[:2] == ["        "+literal, "    } else {"] and
              lines[3:] == ["    }"], "wrong exception polarity or body")
        loc = location(name, text, m.start(5)+body.index(literal), literal)
        lines = [lines[2]]
    check(len(lines) == 1, "extra Sail command")
    call = re.fullmatch(r" +(decode_\w+)\(([\w, ]*)\)", lines[0])
    check(call, "unknown decoder exit")
    args = call[2].split(", ") if call[2] else []
    check(Counter(args) == Counter(bindings.keys()), "unused or duplicate field")
    return group, Row(int(num), need, avoid, nested, invalid,
                      "z"+call[1].replace("z", "zz"), [bindings[x] for x in args], loc)


def boundaries(start, end):
    tables, misses, routes = {}, {}, {}
    tail = end[end.index("function clause "):].splitlines()
    for line in filter(None, tail):
        if line.startswith("end "):
            break
        literal = "throw (Error_Undefined())"
        g = re.fullmatch(r"function clause __Decode(\w+)\(_, _\) = "+re.escape(literal), line)[1]
        check(g not in tables, "duplicate catch-all")
        tables[g] = []
        misses[g] = location("src/decode_end.sail", end, end.index(line)+line.index(literal), literal)
    for entry in ("A64", "A32"):
        key = "function clause __Decode"+entry+"(pc, opcode) =\n  match opcode {\n"
        rows = end.split(key)[1].split("\n  }")[0].splitlines()
        routes[entry] = []
        for row in rows:
            arm = re.fullmatch(r"  (.+) => __Decode("+entry+r"_\w+)\(pc, opcode\),", row)
            routes[entry].append((selector(arm[1]), arm[2]))
        check(Counter(t for _, t in routes[entry]) == Counter(g for g in tables if g.startswith(entry)),
              "missing or repeated group")
    names = {*tables, *routes}
    check(len(names) == 21 and end.count("__Decode") == 59 and
          start.count("__Decode") == 42 and "register SEE : int\n" in start,
          "unexpected scattered declarations")
    for g in names:
        n = 16 if g == "T16" else 32
        check(f"val __Decode{g} : (int, bits({n})) -> unit\n" in start and
              f"scattered function __Decode{g}\n" in start and f"end __Decode{g}\n" in end,
              "wrong decoder type or scope")
    return tables, misses, routes


def read(root):
    info, _, _ = pin.arm(root, "new")
    files = {name: pin.read(root/name, 12 << 20, h).decode() for name, h in info["inputs"]}
    check([f for f in files if "function clause __Decode" in files[f]] == [*INSTRUCTIONS, "src/decode_end.sail"],
          "unexpected scattered file order")
    tables, misses, routes = boundaries(files["src/decode_start.sail"], files["src/decode_end.sail"])
    for name in INSTRUCTIONS:
        text = files[name]
        matches = list(HEAD.finditer(text))
        check(len(matches) == text.count("function clause __Decode"), "unread source clause")
        for match in matches:
            group, row = clause(name, text, match)
            tables[group].append(row)
    all_rows = [r for rows in tables.values() for r in rows]
    check(sorted(r.tag for r in all_rows) == list(range(1, 3940)) and
          len({r.target for r in all_rows}) == 3939, "unknown tags or duplicate handlers")
    return tables, misses, routes
