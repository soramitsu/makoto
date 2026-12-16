"""Project the public insert and remove callers in the linked store's C.

Preserve the descriptor assignments, both branch joins, early return and
explicit drops. The reviewed source digest covers the translation unit.
Body edits below exercise the same projection independently of that pin.
"""
from hashlib import sha256
from pathlib import Path
import re

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS


INSERT = "static mk_e8 mk_fn22(mk_s4 *restrict v0, mk_s5 v1, mk_vec_uint8_t v2)"
REMOVE = "static mk_opt_mk_vec_uint8_t mk_fn24(mk_s4 *restrict v0, mk_s5 *v1)"
TYPES = {
    "mk_e8": "Except Unit (Option V)",
    "mk_opt_mk_vec_uint8_t": "Option V",
    "mk_opt_uint64_t": "Option Nat",
    "mk_s6": "K × V",
    "mk_s7": "Unit",
    "mk_vec_uint8_t": "V",
    "uint64_t": "Nat",
    "uint8_t": "Bool",
}


def body(source, fn):
    require(fn in (INSERT, REMOVE), "unknown public table caller")
    lines = source.split("\n")
    head = fn + " {"
    require(lines.count(fn + ";") == lines.count(head) == 1, "changed C dispatch signature")
    start = lines.index(head) + 1
    block = lines[start:lines.index("}", start)]
    params = ["    (void)&v0;", "    (void)&v1;"]
    if fn == INSERT:
        params.append("    (void)&v2;")
    require(block[:len(params)] == params, "changed dispatch parameters")
    rows = block[len(params):]
    locals_ = {"v1": "K"}
    if fn == INSERT:
        locals_["v2"] = "V"
    while rows and rows[0].startswith("    MK_UNUSED_LOCAL "):
        match = re.fullmatch(r"    MK_UNUSED_LOCAL (\w+) (v\d+(?:, v\d+)*);", rows.pop(0))
        require(match and match[1] in TYPES, "malformed C dispatch local")
        for x in match[2].split(", "):
            require(x not in locals_, "duplicate C dispatch local")
            locals_[x] = TYPES[match[1]]
    expected = 22 if fn == INSERT else 15
    require(set(locals_) == {f"v{i}" for i in range(1, expected + 1)}, "wrong dispatch locals")
    return locals_, rows


def project(source, fn):
    insert = fn == INSERT
    types, rows = body(source, fn)
    key = "&(v1)" if insert else "&((*v1))"
    slot = r"&\(\(\*v0\)\.f0\.data\[(v\d+)\]\)"
    calls = [
        (rf"mk_fn25\({re.escape(key)}\)", ".hash v1", "Nat"),
        (rf"mk_fn27\({slot}, {re.escape(key)}\)", ".find {} v1", "Option Nat"),
        (rf"mk_fn31\({slot}, (v\d+), (v\d+)\)", ".replace {} {} {}", "V"),
        (rf"mk_fn29\({slot}, (v\d+)\)", ".append {} {}", "Bool"),
        (rf"mk_fn32\({slot}, (v\d+)\)", ".erase {} {}", "K × V"),
    ]
    expr = [
        (r"(v\d+)", "{}"),
        (r"\((v\d+)\) % UINT64_C\(([1-4])\)", "{} % {}"),
        (r"!\((v\d+)\)", "!{}"),
        (r"\(mk_s6\)\{ (v\d+), (v\d+) \}", "({}, {})"),
        (r"\(mk_s7\)\{0\}", "()"),
        (r"\(mk_vec_uint8_t\)\{0\}", "zero"),
        (r"\(mk_opt_mk_vec_uint8_t\)\{0\}", "none"),
        (r"\(mk_opt_mk_vec_uint8_t\)\{ \.tag = 1, \.value = (v\d+) \}", "some {}"),
        (r"\(mk_e8\)\{ \.tag = UINT32_C\(0\), \.u = \{ \.v0 = \{ (v\d+) \} \} \}", ".ok {}"),
        (r"\(mk_e8\)\{ \.tag = UINT32_C\(1\), \.u = \{ \.v1 = \{ (v\d+) \} \} \}", ".error {}"),
    ]

    # Locals shadow earlier snapshots. Keep the field overwrite separate
    # from the save and the copy out of the C block.
    def statement(line, initialized):
        def read(x):
            require(x in initialized, f"uninitialized C dispatch operand {x}")
            return x

        drop = re.fullmatch(r"mk_drop_mk_s([56])\(&\((v\d+)\)\);", line)
        if drop:
            op = "dropKey" if drop[1] == "5" else "dropEntry"
            return f".{op} {read(drop[2])} <|"
        store = re.fullmatch(r"(v\d+)\.f1 = (v\d+);", line)
        if store:
            target, value = map(read, store.groups())
            return f"let {target} := ({target}.1, {value})"
        save = re.fullmatch(r"mk_vec_uint8_t previous = (v\d+)\.f1;", line)
        if save:
            require("previous" not in initialized, "repeated C dispatch save")
            initialized.add("previous")
            return f"let previous := {read(save[1])}.2"
        assignment = re.fullmatch(r"(v\d+) = (.+);", line)
        require(assignment and assignment[1] in types, f"unrecognized C dispatch statement {line}")
        dest, rhs = assignment.groups()
        ty = types[dest]
        # Exclude designated union fields .v0 and .v1 and the table v0.
        for src in re.findall(r"(?<!\.)\bv[1-9]\d*\b", rhs):
            read(src)
        initialized.add(dest)
        for pattern, op, result in calls:
            match = re.fullmatch(pattern, rhs)
            if match:
                require(ty == result, "changed C call result type")
                return f"{op.format(*match.groups())} fun {dest} =>"
        if rhs == "previous":
            return f"let {dest} : {ty} := {read(rhs)}"
        for pattern, op in expr:
            match = re.fullmatch(pattern, rhs)
            if match:
                return f"let {dest} : {ty} := {op.format(*match.groups())}"
        raise ValueError(f"unrecognized C dispatch expression {rhs}")

    # Each arm continues at the common suffix unless it returns early.
    # The inner if has no else and its entire true arm ends in return.
    def block(lines, initialized, pad):
        output = []
        for i, raw in enumerate(lines):
            line = raw.strip()
            if line == "{":
                end = lines.index("        }", i + 1)
                items = lines[i+1:end]
                require(items and items[0].strip().startswith("mk_vec_uint8_t previous = "),
                        "wrong C descriptor scope")
                for item in items:
                    output.append(pad + statement(item.strip(), initialized))
                initialized.remove("previous")
                return output + block(lines[end+1:], initialized, pad)
            option = re.fullmatch(r"if \(\((v\d+)\)\.tag\) \{", line)
            if option:
                tag = option[1]
                require(tag in initialized and types[tag] == "Option Nat", "wrong C option test")
                end = lines.index("    }", i + 1)
                require(lines[end+1:end+2] == ["    else {"], "missing C dispatch else")
                stop = lines.index("    }", end + 2)
                tail = lines[stop+1:]
                unpack = re.fullmatch(rf"        (v\d+) = \({tag}\)\.value;", lines[i+1])
                require(unpack and types.get(unpack[1]) == "Nat", "wrong C option payload")
                output += [pad + f"match {tag} with", pad + f"| some {unpack[1]} =>"]
                output += block(lines[i+2:end] + tail, initialized | {unpack[1]}, pad + "  ")
                output += [pad + "| none =>"]
                return output + block(lines[end+2:stop] + tail, initialized.copy(), pad + "  ")
            branch = re.fullmatch(r"if \((v\d+)\) \{", line)
            if branch:
                cond = branch[1]
                require(cond in initialized and types[cond] == "Bool", "wrong C dispatch test")
                end = lines.index("        }", i + 1)
                output += [pad + f"if {cond} then"]
                output += block(lines[i+1:end], initialized.copy(), pad + "  ")
                output += [pad + "else"]
                return output + block(lines[end+1:], initialized, pad + "  ")
            ret = re.fullmatch(r"return (v\d+);", line)
            if ret:
                require(i + 1 == len(lines) and ret[1] in initialized, "wrong C dispatch return")
                value = ret[1] if insert else f"(.ok {ret[1]})"
                return output + [pad + ".done " + value]
            output.append(pad + statement(line, initialized))
        raise ValueError("C dispatch path lacks a return")

    return "\n".join(block(rows, {"v1", "v2"} if insert else {"v1"}, "  "))


EDITS = (
    ("missed", INSERT, "v5 = (v4) % UINT64_C(4)", "v5 = (v4) % UINT64_C(2)"),
    ("redirected", INSERT, "v9 = (v4) % UINT64_C(4)", "v9 = (v4) % UINT64_C(2)"),
    ("wrongReturn", INSERT, "v11 = v10;", "v11 = v2;"),
    ("keptKey", INSERT, "        mk_drop_mk_s5(&(v1));\n", ""),
    ("wrongAppend", INSERT, "v14 = (v4) % UINT64_C(4)", "v14 = (v4) % UINT64_C(2)"),
    ("reversed", INSERT, "v18 = !(v17);", "v18 = v17;"),
    ("wrongErase", REMOVE, ".data[v8]), v7);", ".data[v8]), v3);"),
    ("stale", REMOVE, "            v10.f1 = v12;\n", ""),
    ("lostValue", REMOVE, "v13 = previous;", "v13 = v12;"),
    ("keptPair", REMOVE, "        mk_drop_mk_s6(&(v10));\n", ""),
)


def omissions(source, programs):
    # Remove each executable line in isolation, before digest checking.
    # The two drops and the swap's field store are the only omissions
    # that still yield a program. Lean checks all three below.
    lines = source.split("\n")
    changed = set()
    rejected = 0
    for fn, code in programs.items():
        _, rows = body(source, fn)
        end = lines.index("}", lines.index(fn + " {") + 1)
        for i in range(end - len(rows), end):
            if not (lines[i].endswith(";") or lines[i].lstrip().startswith("if ")):
                continue
            try:
                edited = project("\n".join(lines[:i] + lines[i+1:]), fn)
            except ValueError:
                rejected += 1
            else:
                require(edited != code, f"unobserved C dispatch omission at {i+1}")
                changed.add((fn, lines[i] + "\n"))
    expected = {(fn, old) for _, fn, old, new in EDITS if not new}
    require(rejected == 43 and changed == expected, "changed C dispatch omission coverage")


def render(raw: bytes):
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before public table replay")
    source = raw.decode("ascii")
    programs = {fn: project(source, fn) for fn in (INSERT, REMOVE)}
    omissions(source, programs)
    controls = []
    for name, fn, old, new in EDITS:
        start = source.index(fn + " {\n")
        stop = source.index("\n}\n", start)
        segment = source[start:stop]
        require(segment.count(old) == 1, f"wrong C dispatch edit site {name}")
        edited = source[:start] + segment.replace(old, new) + source[stop:]
        code = project(edited, fn)
        require(code != programs[fn], f"ineffective C dispatch edit {name}")
        args = "(v1 : K) (v2 : V)" if fn == INSERT else "(zero : V) (v1 : K)"
        controls.append(f"private def {name} {args} : Event K V :=\n{code}")
    result = Path(__file__).with_name("DispatchC.lean.inc").read_text(encoding="utf-8")
    for marker, value in [("@insert@", programs[INSERT]), ("@remove@", programs[REMOVE]),
                          ("@edits@", "\n\n".join(controls))]:
        require(result.count(marker) == 1, f"wrong C dispatch marker {marker}")
        result = result.replace(marker, value)
    return result


def check(work, env):
    prove_module(work, "DispatchC", "", render((work / "process.c").read_bytes()), env)
    print(f"Checked public C table dispatch, local drops, {len(EDITS)} edits and 46 line omissions.", flush=True)
