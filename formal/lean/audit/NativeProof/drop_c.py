"""Decode the pinned table destructor down to descriptor calls and free."""
from hashlib import sha256
from pathlib import Path
import re

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS

TABLE = "mk_drop_mk_s4"
ARRAY = "mk_drop_mk_a4_mk_vec_mk_s6"
VECTOR = "mk_drop_mk_vec_mk_s6"
ENTRY = "mk_drop_mk_s6"
FREE = "mk_heap_free"
BODIES = (TABLE, ARRAY, VECTOR, ENTRY, FREE)
KEY = "    mk_drop_mk_s5(&(x->f0));"
VALUE = "    mk_drop_mk_vec_uint8_t(&(x->f1));"
EDITS = (
    ("shortArray", ARRAY, "i < 4", "i < 3"),
    ("firstOnly", ARRAY, "x->data[i]", "x->data[0]"),
    ("staleEntry", VECTOR, "i < x->len", "i < x->cap"),
    ("skipEmpty", VECTOR, "if (x->cap)", "if (x->len)"),
    ("freeSentinel", VECTOR, "if (x->cap)", "if (1)"),
    ("swapped", ENTRY, KEY + "\n" + VALUE, VALUE + "\n" + KEY),
    ("noFree", FREE, "free(p);", "(void)p;"),
)


def bodies(source):
    lines = source.split("\n")
    result = {}
    for name in BODIES:
        if name == FREE:
            head = "static inline void mk_heap_free(void *p, uint64_t size, uint64_t align) {"
        else:
            head = f"static void {name}({name.removeprefix('mk_drop_')} *x) {{"
        require(lines.count(head) == 1, f"missing or duplicate destructor {name}")
        start = lines.index(head) + 1
        result[name] = "\n".join(lines[start:lines.index("}", start)])
    return result


def decode(parts):
    require(parts[TABLE] == "    mk_drop_mk_a4_mk_vec_mk_s6(&(x->f0));", "changed table drop")
    loop = re.fullmatch(r"    for \(size_t i = 0; i < ([34]); \+\+i\) "
                        r"mk_drop_mk_vec_mk_s6\(&\(x->data\[([i0])\]\)\);", parts[ARRAY])
    require(loop, "changed bucket walk")
    vector = re.fullmatch(r"    for \(uint64_t i = 0; i < x->(len|cap); \+\+i\) mk_drop_mk_s6\(&\(x->ptr\[i\]\)\);\n"
                          r"    if \((x->cap|x->len|1)\) mk_heap_free\(x->ptr, x->cap \* sizeof\(mk_s6\), "
                          r"_Alignof\(mk_s6\)\);", parts[VECTOR])
    require(vector, "changed bucket cleanup")
    fields = parts[ENTRY].split("\n")
    require(fields in ([KEY, VALUE], [VALUE, KEY]), "changed descriptor cleanup")
    release = re.fullmatch(r"    \(void\)size;\n    \(void\)align;\n    (free\(p\)|\(void\)p);", parts[FREE])
    require(release, "changed heap free")
    cond = {"x->cap": ".capacity", "x->len": ".length", "1": ".always"}[vector[2]]
    return "⟨" + ", ".join([loop[1], str(loop[2] == "0").lower(), str(vector[1] == "cap").lower(),
                            cond, str(fields[0] == VALUE).lower(), str(release[1] == "free(p)").lower()]) + "⟩"


def project(source):
    return decode(bodies(source))


def render(raw):
    parts = bodies(raw.decode("ascii"))
    program = decode(parts)
    require(sha256(raw).hexdigest() == PROCESS, "review changed C table destruction")
    edits = []
    for label, name, before, after in EDITS:
        require(parts[name].count(before) == 1, f"missing table destructor control {label}")
        changed = decode({**parts, name: parts[name].replace(before, after)})
        require(changed != program, f"unchanged table destructor control {label}")
        edits.append(f"private def {label} : Program := {changed}")
    source = Path(__file__).with_name("DropC.lean.inc").read_text(encoding="utf-8")
    require(source.count("@program@") == source.count("@edits@") == 1, "review DropC markers")
    return source.replace("@program@", program).replace("@edits@", "\n".join(edits))


def check(work, env):
    prove_module(work, "DropC", "", render((work / "process.c").read_bytes()), env)
    print(f"Checked table destruction and {len(EDITS)} changed C paths.", flush=True)
