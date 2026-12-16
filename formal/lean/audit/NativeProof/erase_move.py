"""Project the linked store's generated mk_fn32 at its reviewed C ABI.

Only this pinned translation reaches the compiler. Mutations of the body
are inputs to the same projector and are evaluated solely in Lean.
"""
import hashlib
from pathlib import Path
import re
import subprocess

from get_allocation import require
from linked_goals import prove_module
import wide_reserve


# The entry contract also exercised by wide_reserve.c. The actual C
# expressions multiply by sizeof(mk_s6), including any ABI padding.
ABI = b"""
_Static_assert(sizeof(size_t) == 8 && sizeof(uint64_t) == 8, "erase widths");
_Static_assert(sizeof(mk_s5) == 24 && sizeof(mk_vec_uint8_t) == 24, "entry fields");
_Static_assert(sizeof(mk_s6) == 48 && _Alignof(mk_s6) == 8 &&
               offsetof(mk_s6, f0) == 0 && offsetof(mk_s6, f1) == 24, "erase stride");
"""

BEGIN = """static mk_s6 mk_fn32(mk_vec_mk_s6 *restrict v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    mk_s6 v4;
    (void)&v4;
    mk_s6 v5;
    (void)&v5;
     {
        uint64_t at = v1;
"""
END = """        v4 = removed;
    }
    v5 = v4;
    return v5;
}"""


def body(raw: bytes) -> str:
    text = raw.decode("ascii")
    require(text.count(BEGIN) == 1, "review generated mk_fn32 parameters")
    rows, end, _ = text.split(BEGIN)[1].partition("\n" + END + "\n")
    require(end, "review generated mk_fn32 return")
    return rows


def project(rows: str) -> str:
    """Read the guard, saved slot, overlapping move and length assignment in order."""
    def operands(line, schema):
        match = re.fullmatch("(.+?)".join(re.escape(s) for s in schema.split("{}")), line)
        require(match, f"unrecognized mk_fn32 instruction {line!r}")
        return match.groups()

    check, save, move, shorten = rows.splitlines()
    op, = operands(check, "        if (at {} ((*v0)).len) mk_intrinsic_fault();")
    old, = operands(save, "        mk_s6 removed = ((*v0)).ptr[{}];")
    dst, src, omit, element = operands(
        move, "        memmove(&((*v0)).ptr[{}], &((*v0)).ptr[{}], "
              "(size_t)(((*v0)).len - at - {}) * sizeof({}));")
    dec, = operands(shorten, "        ((*v0)).len -= {};")
    require(omit in ("0", "1", "2") and dec in ("0", "1"), "unexpected erase literal")
    guard = {">=": ".ge", ">": ".gt"}[op]
    index = {"0": ".zero", "at": ".atIndex", "at + 1": ".next"}
    stride = {"mk_s6": 48, "mk_s5": 24}[element]
    return f"⟨{guard}, {index[old]}, {index[dst]}, {index[src]}, {omit}, {stride}, {dec}⟩"


EDITS = (
    ("lateGuard", "at >= ", "at > "),
    ("saveFirst", "removed = ((*v0)).ptr[at]", "removed = ((*v0)).ptr[0]"),
    ("lateDest", "ptr[at],", "ptr[at + 1],"),
    ("sameSource", "ptr[at + 1],", "ptr[at],"),
    ("shortMove", ".len - at - 1", ".len - at - 2"),
    ("longMove", ".len - at - 1", ".len - at - 0"),
    ("wrongStride", "sizeof(mk_s6)", "sizeof(mk_s5)"),
    ("staleLength", ".len -= 1;", ".len -= 0;"),
)


def render(raw: bytes) -> str:
    require(hashlib.sha256(raw).hexdigest() == wide_reserve.PROCESS,
            "review changed process C and entry layout before replaying mk_fn32")
    rows = body(raw)
    program = project(rows)
    edits = []
    for label, before, after in EDITS:
        require(rows.count(before) == 1, f"missing unique mk_fn32 control {label}")
        changed = project(rows.replace(before, after))
        require(changed != program, f"unobserved mk_fn32 edit {label}")
        edits.append(f"private def {label} : Program := {changed}")
    source = Path(__file__).with_name("EraseMove.lean.inc").read_text(encoding="utf-8")
    require(source.count("@program@") == source.count("@edits@") == 1, "review EraseMove markers")
    return source.replace("@program@", program).replace("@edits@", "\n".join(edits))


def check(work, env):
    raw = (work / "process.c").read_bytes()
    source = render(raw)
    subprocess.run(["cc", "-std=c11", "-x", "c", "-fsyntax-only", "-"],
                   input=raw + ABI, env=env, check=True)
    prove_module(work, "EraseMove", "", source, env)
    print(f"Replayed mk_fn32 entry movement with {len(EDITS)} changed C fragments", flush=True)
