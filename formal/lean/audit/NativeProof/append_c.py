"""Project the pinned C bucket append helper and its Boolean caller.

Only the unchanged C is sent to the compiler. Edited fragments pass
through the same instruction reader and their outcomes are checked by Lean.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS

ABI = b"""
_Static_assert(sizeof(mk_s6) == 48 && _Alignof(mk_s6) == 8 &&
               offsetof(mk_s6, f0) == 0 && offsetof(mk_s6, f1) == 24, "append entry layout");
_Static_assert(sizeof(mk_s5) == 24 && _Alignof(uint8_t) == 1, "append control layouts");
"""

# Local copies and the order of calls, writes, drops and exits are fixed.
# Read all variable operands below, rejecting every other change.
HELPER = """     {
        uint8_t ok;
        ((*v0)).ptr = mk_vec_grow(((*v0)).ptr, ((*v0)).len, &((*v0)).cap, UINT64_C(@amount@), sizeof(@size@), _Alignof(@align@), &ok);
        v2 = ok;
    }
    v3 = v2;
    v4 = @negate@(v3);
    if (v4) {
        v5 = (mk_s7){0};
        v6 = (mk_e9){ .tag = UINT32_C(@error@), .u = { .v1 = { v5 } } };
        @release@
        return v6;
    }
     {
        if (((*v0)).len @guard@ ((*v0)).cap) mk_intrinsic_fault();
        ((*v0)).ptr[@dest@] = v1;
        ((*v0)).len += @inc@;
    }
    v7 = (mk_e9){ .tag = UINT32_C(@success@), .u = { .v0 = { (mk_unit){0} } } };
    return v7;"""

WRAPPER = """    v4 = mk_fn28(&((*v0)), v1);
    v5 = v4;
    if ((v5).tag == UINT32_C(@tag@)) {
        return @yes@;
    }
    else {
        return @no@;
    }"""

BIT = {"0": "false", "1": "true"}
TAG = {"0": "0", "1": "1"}
FIELDS = {
    "amount": {"0": "0", "1": "1", "2": "2"},
    "size": {"mk_s6": "48", "mk_s5": "24"},
    "align": {"mk_s6": "8", "uint8_t": "1"},
    "negate": {"!": "true", "": "false"},
    "release": {"mk_drop_mk_s6(&(v1));": "true", "(void)v1;": "false"},
    "error": TAG,
    "guard": {">=": "true", "<=": "false"},
    "dest": {"((*v0)).len": "true", "0": "false"},
    "inc": TAG,
    "success": TAG,
    "tag": TAG,
    "yes": BIT,
    "no": BIT,
}


def body(lines, signature, first, locals_):
    head = signature + " {"
    require(lines.count(signature + ";") == 1 and lines.count(head) == 1,
            "missing or duplicate C append function")
    start = lines.index(head) + 1
    rows = lines[start:lines.index("}", start)]
    prefix = ["    (void)&v0;", "    (void)&v1;"]
    for i, ty in enumerate(locals_, first):
        prefix.extend([f"    {ty} v{i};", f"    (void)&v{i};"])
    require(rows[:len(prefix)] == prefix, "changed C append locals")
    return "\n".join(rows[len(prefix):])


def bodies(raw: bytes):
    lines = raw.decode("ascii").split("\n")
    args = "(mk_vec_mk_s6 *restrict v0, mk_s6 v1)"
    helper = body(lines, "static mk_e9 mk_fn28" + args, 2,
                  ["uint8_t"] * 3 + ["mk_s7", "mk_e9", "mk_e9"])
    wrapper = body(lines, "static uint8_t mk_fn29" + args, 4, ["mk_e9", "mk_e9", "uint8_t"])
    return helper + "\n" + wrapper


def project(rows):
    schema = (HELPER + "\n" + WRAPPER).split("@")
    require(sorted(schema[1::2]) == sorted(FIELDS), "missing or duplicate C append field")
    pattern = re.escape(schema[0])
    for name, text in zip(schema[1::2], schema[2::2], strict=True):
        options = "|".join(map(re.escape, FIELDS[name]))
        pattern += f"(?P<{name}>{options})" + re.escape(text)
    match = re.fullmatch(pattern, rows)
    require(match, "changed C append control flow or operands")
    return "⟨" + ", ".join(values[match[name]] for name, values in FIELDS.items()) + "⟩"


EDITS = (
    ("reserveZero", "UINT64_C(1)", "UINT64_C(0)"),
    ("reserveTwo", "UINT64_C(1)", "UINT64_C(2)"),
    ("wrongStride", "sizeof(mk_s6)", "sizeof(mk_s5)"),
    ("wrongAlignment", "_Alignof(mk_s6)", "_Alignof(uint8_t)"),
    ("inverted", "!(v3)", "(v3)"),
    ("missingDrop", "mk_drop_mk_s6(&(v1));", "(void)v1;"),
    ("badError", ".tag = UINT32_C(1)", ".tag = UINT32_C(0)"),
    ("wrongGuard", ".len >= ", ".len <= "),
    ("overwrite", "ptr[((*v0)).len]", "ptr[0]"),
    ("staleLength", ".len += 1;", ".len += 0;"),
    ("badSuccess", ".tag = UINT32_C(0)", ".tag = UINT32_C(1)"),
    ("compareSuccess", ".tag == UINT32_C(1)", ".tag == UINT32_C(0)"),
    ("hideFailure", "return 0;", "return 1;"),
    ("hideSuccess", "return 1;", "return 0;"),
)


def render(raw: bytes):
    rows = bodies(raw)
    program = project(rows)
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before append replay")
    edits = []
    for label, before, after in EDITS:
        require(rows.count(before) == 1, f"missing unique C append control {label}")
        changed = project(rows.replace(before, after))
        require(changed != program, f"ineffective C append control {label}")
        edits.append(f"private def {label} : Program := {changed}")
    source = Path(__file__).with_name("AppendC.lean.inc").read_text(encoding="utf-8")
    require(source.count("@program@") == source.count("@edits@") == 1, "review AppendC markers")
    return source.replace("@program@", program).replace("@edits@", "\n".join(edits))


def check(work, env):
    raw = (work / "process.c").read_bytes()
    source = render(raw)
    subprocess.run(["cc", "-std=c11", "-x", "c", "-fsyntax-only", "-"],
                   input=raw + ABI, env=env, check=True)
    prove_module(work, "AppendC", "", source, env)
    print(f"Replayed mk_fn28 and mk_fn29 with {len(EDITS)} changed C fragments.", flush=True)
