"""Project the two emitted C helpers for replacement at an existing index.

Accept only these declarations, element types, guard, call and descriptor
assignments. The full file digest pins the surrounding translation unit.
Changed-body controls use the same projection before checking their results
in Lean, independently of the release digest.
"""
from hashlib import sha256
from pathlib import Path
import re

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS

SET = "static mk_vec_uint8_t mk_fn30(mk_s6 *restrict v0, mk_vec_uint8_t v1)"
REPLACE = "static mk_vec_uint8_t mk_fn31(mk_vec_mk_s6 *restrict v0, uint64_t v1, mk_vec_uint8_t v2)"
LAYOUT = (
    "typedef struct { uint8_t *ptr; uint64_t len; uint64_t cap; } mk_vec_uint8_t;",
    "typedef struct { mk_vec_uint8_t f0; } mk_s5;",
    "typedef struct { mk_s5 f0; mk_vec_uint8_t f1; } mk_s6;",
    "typedef struct { mk_s6 *ptr; uint64_t len; uint64_t cap; } mk_vec_mk_s6;",
)
GUARD = "    v5 = ((v1) < ((*v0)).len ? ({}) : (v1) % (((*v0)).len + (((*v0)).len == 0)));"
SAVE = "        mk_vec_uint8_t previous = (*v0).f1;"
WRITE = "        (*v0).f1 = v1;"


def body(source_lines, signature, params, locals_):
    head = signature + " {"
    require(source_lines.count(signature + ";") == 1 and source_lines.count(head) == 1,
            "missing or repeated C replacement function")
    start = source_lines.index(head) + 1
    lines = source_lines[start:source_lines.index("}", start)]
    prefix = [f"    (void)&v{i};" for i in range(params)]
    for ty, i in locals_:
        prefix.extend((f"    {ty} v{i};", f"    (void)&v{i};"))
    require(lines[:len(prefix)] == prefix, "changed C replacement locals")
    return lines[len(prefix):]


def steps(rows, args, locals_, *, setter=False):
    # Only the setter can access the value field. The block-scoped
    # previous descriptor is dead before the outer return.
    names = {f"v{i}": f"(.localId {i})" for i in (*args, *locals_)}
    available = {f"v{i}" for i in args}
    if setter:
        names["(*v0).f1"] = ".field"
        available.add("(*v0).f1")
    result = []
    for line in rows[:-1]:
        if line == "    }" and setter:
            require("previous" in available, "missing saved descriptor")
            available.remove("previous")
            continue
        dest, sep, src = line.strip().removesuffix(";").partition(" = ")
        require(sep and line.endswith(";") and src in available, "invalid C descriptor assignment")
        if dest == "mk_vec_uint8_t previous" and setter:
            require("previous" not in names, "duplicate saved descriptor")
            dest = "previous"
            names[dest] = ".saved"
        require(dest in names, "wrong C descriptor destination")
        result.append(f".assign {names[dest]} {names[src]}")
        available.add(dest)
    ret = rows[-1].removeprefix("    return ").removesuffix(";")
    require(rows[-1] == f"    return {ret};" and ret in available, "wrong C descriptor return")
    result.append(".done " + names[ret])
    return "[" + ", ".join(result) + "]"


def project(source):
    lines = source.split("\n")
    for decl in LAYOUT:
        require(lines.count(decl) == 1, "wrong C replacement layout")
    vec = "mk_vec_uint8_t"
    setter = body(lines, SET, 2, [(vec, 4), (vec, 5)])
    require(len(setter) == 7 and setter[0] == "     {" and setter[4] == "    }", "changed swap block")
    swap = steps(setter[1:], (1,), (4, 5), setter=True)
    guard, call, bind, ret = body(lines, REPLACE, 3, [("uint64_t", 5), (vec, 6), (vec, 7)])
    require(guard in (GUARD.format("v1"), GUARD.format("0")), "wrong C replacement guard")
    hit = ".input" if guard == GUARD.format("v1") else ".zero"
    site = re.fullmatch(r"    v6 = mk_fn30\(&\(\(\*v0\)\.ptr\[(v5|0)\]\), v2\);", call)
    require(site, "wrong C setter call")
    index = ".checked" if site[1] == "v5" else ".first"
    tail = steps([bind, ret], (2, 6), (7,))
    return f"⟨{swap}, {hit}, {index}, {tail}⟩"


def render(raw: bytes):
    source = raw.decode("ascii")
    code = project(source)
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before replacement replay")
    altered = {
        "reversed": (SET, SAVE + "\n" + WRITE, WRITE + "\n" + SAVE),
        "ignored": (SET, WRITE, "        (*v0).f1 = previous;"),
        "lost": (SET, "    v5 = v4;", "    v5 = v1;"),
        "badGuard": (REPLACE, GUARD.format("v1"), GUARD.format("0")),
        "wrongSlot": (REPLACE, "(*v0).ptr[v5]", "(*v0).ptr[0]"),
        "wrongReply": (REPLACE, "    return v7;", "    return v2;"),
    }
    template = Path(__file__).with_name("ReplaceC.lean.inc").read_text(encoding="utf-8")
    require(template.count("@program@") == 1, "missing or duplicate replacement program")
    template = template.replace("@program@", code)
    for label, (fn, before, after) in altered.items():
        start = source.index(fn + " {\n")
        end = source.index("\n}\n", start)
        block = source[start:end]
        require(block.count(before) == 1, "changed replacement control site")
        changed = project(source[:start] + block.replace(before, after) + source[end:])
        marker = f"@{label}@"
        require(changed != code and template.count(marker) == 1, "ineffective C replacement control")
        template = template.replace(marker, changed)
    return template


def check(work, env):
    prove_module(work, "ReplaceC", "", render((work / "process.c").read_bytes()), env)
    print("Checked C replacement at every valid index and six altered assignments or indices.", flush=True)
