"""Read the emitted table and store constructors, including C zero initializers."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS

ABI = b"""
_Static_assert(sizeof(mk_vec_mk_s6) == 24 && offsetof(mk_vec_mk_s6, ptr) == 0 &&
               offsetof(mk_vec_mk_s6, len) == 8 && offsetof(mk_vec_mk_s6, cap) == 16, "bucket fields");
_Static_assert(sizeof(mk_s4) == 96 && offsetof(mk_s4, f0) == 0 &&
               offsetof(mk_a4_mk_vec_mk_s6, data) == 0, "table fields");
_Static_assert(sizeof(mk_s2) == 104 && offsetof(mk_s2, f0) == 0 &&
               offsetof(mk_s2, f1) == 96 && sizeof(mk_box_mk_s0) == 8, "store fields");
"""


def bodies(raw: bytes):
    lines = raw.decode("ascii").split("\n")

    def body(signature, types):
        head = signature + " {"
        require(lines.count(signature + ";") == 1 and lines.count(head) == 1,
                "missing or duplicate C constructor")
        start = lines.index(head) + 1
        rows = lines[start:lines.index("}", start)]
        prefix = []
        for i, ty in enumerate(types):
            prefix.extend([f"    {ty} v{i};", f"    (void)&v{i};"])
        require(rows[:len(prefix)] == prefix, "changed C constructor locals")
        return rows[len(prefix):]

    table = body("static mk_s4 mk_fn21(void)", ["mk_vec_mk_s6"] * 4 + ["mk_a4_mk_vec_mk_s6", "mk_s4"])
    store = body("static mk_s2 mk_fn11(void)", ["mk_s4", "mk_box_mk_s0", "mk_s2", "mk_s2"])
    require(len(table) == 7 and len(store) == 5, "changed C constructor lengths")
    return "\n".join(table + store)


# Keep omitted members distinct from explicit null or integer initializers.
VECTORS = {
    "0": "(some .null) none none",
    ".ptr = &(mk_s6){0}": "(some .automatic) none none",
    ".len = 1": "none (some 1) none",
    ".cap = 1": "none none (some 1)",
}
STORE = [
    {"v0 = mk_fn21();": ".call 0", "(void)&v0;": ".skip"},
    {"v1 = (mk_box_mk_s0){0};": ".link 1 .null", "v1 = &(mk_s0){0};": ".link 1 .automatic",
     "(void)&v1;": ".skip"},
    {"v2 = (mk_s2){ v0, v1 };": ".pair 2 0 1", "(void)&v2;": ".skip"},
    {"v3 = v2;": ".copy 3 2", "(void)&v3;": ".skip"},
    {"return v3;": ".exit 3"},
]


def project(rows):
    lines = rows.split("\n")
    require(len(lines) == 12 and all(line.startswith("    ") for line in lines), "changed C constructor body")
    lines = [line[4:] for line in lines]
    table = []
    for i, row in enumerate(lines[:4]):
        if row == f"(void)&v{i};":
            table.append(".skip")
            continue
        init = re.fullmatch(rf"v{i} = \(mk_vec_mk_s6\)\{{(.+)\}};", row)
        require(init and init[1] in VECTORS, "changed C vector initializer")
        table.append(f".init {i} {VECTORS[init[1]]}")
    array = re.fullmatch(r"v4 = \(mk_a4_mk_vec_mk_s6\)\{ \.data = \{ "
                         r"v([0-3]), v([0-3]), v([0-3]), v([0-3]) \} \};", lines[4])
    require(array, "changed C bucket array")
    table.append(".array 4 " + " ".join(array.groups()))
    require(lines[5:7] == ["v5 = (mk_s4){ v4 };", "return v5;"], "changed C table return")
    table.extend([".pack 5 4", ".exit 5"])
    store = []
    for row, choices in zip(lines[7:], STORE, strict=True):
        require(row in choices, "changed C store construction")
        store.append(choices[row])
    return "⟨[" + ", ".join(table) + "], [" + ", ".join(store) + "]⟩"


# The changed bodies are only interpreted by Lean. In particular, a read
# without an assignment has no value, and automatic storage cannot escape.
EDITS = (
    ("missingVector", "v1 = (mk_vec_mk_s6){0};", "(void)&v1;"),
    ("stackBuffer", "v0 = (mk_vec_mk_s6){0};", "v0 = (mk_vec_mk_s6){.ptr = &(mk_s6){0}};"),
    ("badLength", "v2 = (mk_vec_mk_s6){0};", "v2 = (mk_vec_mk_s6){.len = 1};"),
    ("badCapacity", "v3 = (mk_vec_mk_s6){0};", "v3 = (mk_vec_mk_s6){.cap = 1};"),
    ("permuted", "v0, v1, v2, v3", "v0, v3, v2, v1"),
    ("repeated", "v0, v1, v2, v3", "v0, v0, v2, v3"),
    ("missingCall", "v0 = mk_fn21();", "(void)&v0;"),
    ("missingLink", "v1 = (mk_box_mk_s0){0};", "(void)&v1;"),
    ("stackLink", "v1 = (mk_box_mk_s0){0};", "v1 = &(mk_s0){0};"),
    ("missingPair", "v2 = (mk_s2){ v0, v1 };", "(void)&v2;"),
    ("missingCopy", "v3 = v2;", "(void)&v3;"),
)


def render(raw: bytes):
    rows = bodies(raw)
    program = project(rows)
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before replaying constructors")
    edits = []
    for label, before, after in EDITS:
        require(rows.count(before) == 1, f"missing unique C constructor control {label}")
        changed = project(rows.replace(before, after))
        require(changed != program, f"ineffective C constructor control {label}")
        edits.append(f"private def {label} : Program := {changed}")
    source = Path(__file__).with_name("FreshC.lean.inc").read_text(encoding="utf-8")
    require(source.count("@program@") == source.count("@edits@") == 1, "review FreshC markers")
    return source.replace("@program@", program).replace("@edits@", "\n".join(edits))


def check(work, env):
    raw = (work / "process.c").read_bytes()
    source = render(raw)
    subprocess.run(["cc", "-std=c11", "-x", "c", "-fsyntax-only", "-"],
                   input=raw + ABI, env=env, check=True)
    prove_module(work, "FreshC", "", source, env)
    print(f"Checked mk_fn21 and mk_fn11 constructors with {len(EDITS)} changed C paths.", flush=True)
