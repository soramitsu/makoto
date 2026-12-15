"""Decode the pinned String and byte-vector destructors and their heap release."""
from hashlib import sha256
from pathlib import Path
import re

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS

KEY = "mk_drop_mk_s5"
VECTOR = "mk_drop_mk_vec_uint8_t"
FREE = "mk_heap_free"
BODIES = (KEY, VECTOR, FREE)
FORWARD = "    mk_drop_mk_vec_uint8_t(&(x->f0));"
EDITS = (
    ("skipKey", KEY, FORWARD, "    (void)x;"),
    ("twiceKey", KEY, FORWARD, FORWARD + "\n" + FORWARD),
    ("skipEmpty", VECTOR, "if (x->cap)", "if (x->len)"),
    ("sentinel", VECTOR, "if (x->cap)", "if (1)"),
    ("wrongSize", VECTOR, "x->cap * sizeof", "x->len * sizeof"),
    ("leak", FREE, "free(p);", "(void)p;"),
)


def bodies(source):
    lines = source.splitlines()
    result = {}
    for name in BODIES:
        if name == FREE:
            head = "static inline void mk_heap_free(void *p, uint64_t size, uint64_t align) {"
        else:
            signature = f"static void {name}({name.removeprefix('mk_drop_')} *x)"
            require(lines.count(signature + ";") == 1, f"changed prototype for {name}")
            head = signature + " {"
        require(lines.count(head) == 1, f"missing or duplicate destructor {name}")
        start = lines.index(head) + 1
        result[name] = "\n".join(lines[start:lines.index("}", start)])
    return result


def decode(parts):
    calls = {"    (void)x;": 0, FORWARD: 1, FORWARD + "\n" + FORWARD: 2}
    require(parts[KEY] in calls, "changed key cleanup")
    vector = re.fullmatch(r"    if \((x->cap|x->len|1)\) mk_heap_free\(x->ptr, x->(cap|len) \* sizeof\(uint8_t\), "
                          r"_Alignof\(uint8_t\)\);", parts[VECTOR])
    require(vector, "changed byte vector cleanup")
    release = re.fullmatch(r"    \(void\)size;\n    \(void\)align;\n    (free\(p\)|\(void\)p);", parts[FREE])
    require(release, "changed heap free")
    guard = {"x->cap": ".capacity", "x->len": ".length", "1": ".always"}[vector[1]]
    return "⟨" + ", ".join([str(calls[parts[KEY]]), guard, str(vector[2] == "cap").lower(),
                            str(release[1] == "free(p)").lower()]) + "⟩"


def project(source):
    return decode(bodies(source))


def render(raw):
    parts = bodies(raw.decode("ascii"))
    program = decode(parts)
    require(sha256(raw).hexdigest() == PROCESS, "review changed C payload destruction")
    edits = []
    for label, name, before, after in EDITS:
        require(parts[name].count(before) == 1, f"missing payload control {label}")
        changed = decode({**parts, name: parts[name].replace(before, after)})
        require(changed != program, f"unchanged payload control {label}")
        edits.append(f"private def {label} : Program := {changed}")
    source = Path(__file__).with_name("PayloadC.lean.inc").read_text(encoding="utf-8")
    require(source.count("@program@") == source.count("@edits@") == 1, "review PayloadC markers")
    return source.replace("@program@", program).replace("@edits@", "\n".join(edits))


def check(work, env):
    prove_module(work, "PayloadC", "", render((work / "process.c").read_bytes()), env)
    print(f"Checked the key and byte vector drops with {len(EDITS)} changed C paths.", flush=True)
