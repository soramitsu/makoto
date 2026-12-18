"""Object layout for the fixed Darwin table fixture. Check it against Clang."""
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re
import subprocess


@dataclass(frozen=True)
class Layout:
    size: int
    alignment: int
    members: tuple[tuple[str, str, int], ...] = ()


TYPES = {name: Layout(width, width) for width, names in (
    (1, ("char", "unsigned char", "signed char", "uint8_t")),
    (2, ("uint16_t",)),
    (4, ("uint32_t", "unsigned int", "int")),
    (8, ("uint64_t", "unsigned long", "unsigned long long", "uintptr_t", "size_t",
         "void *", "FILE *", "mk_box_mk_s0", "off_t")),
) for name in names}
ALIASES = {"struct mk_s0": "mk_s0"}


@cache
def layout(qual: str) -> Layout:
    # Qualifiers do not change object layout, including *restrict * and *const.
    name = " ".join(re.sub(r"\b(?:const|restrict)\b", "", qual).split())
    name = re.sub(r"(?<= at )(?:[^()]*/)?process\.c:", "process.c:", name)
    name = ALIASES.get(name, name)
    if name in TYPES:
        return TYPES[name]
    if name.endswith("*"):
        pointee = name[:-1].rstrip()
        if pointee not in ("FILE", "void"):
            layout(pointee)
        return TYPES["void *"]
    array = re.fullmatch(r"(.+)\[([1-9][0-9]*)\]", name)
    if array:
        element = layout(array[1])
        size = element.size * int(array[2])
        if size < 2**64:
            return Layout(size, element.alignment)
    raise ValueError(f"unsupported table object type {qual!r}")


def sizeof(qual: str) -> int:
    return layout(qual).size


def alignof(qual: str) -> int:
    return layout(qual).alignment


def fields(qual: str) -> tuple[str, ...]:
    members = layout(qual).members
    if not members:
        raise ValueError(f"expected table record, got {qual!r}")
    return tuple(name for name, _, _ in members)


def offset(base: str, field: str) -> int:
    for name, _, at in layout(base).members:
        if name == field:
            return at
    raise ValueError(f"unknown table field {base!r}.{field}")


def record(name, *, union=False, **members):
    width, alignment, items = 0, 1, []
    for field, qual in members.items():
        child = layout(qual)
        alignment = max(alignment, child.alignment)
        at = 0 if union else width + (-width % child.alignment)
        items.append((field, qual, at))
        width = max(width, at + child.size)
    TYPES[name] = Layout(width + (-width % alignment), alignment, tuple(items))


record("mk_slice_uint8_t", data="uint8_t *", len="uint64_t")
record("mk_vec_uint8_t", ptr="uint8_t *", len="uint64_t", cap="uint64_t")
record("mk_s5", f0="mk_vec_uint8_t")
record("mk_s6", f0="mk_s5", f1="mk_vec_uint8_t")
record("mk_vec_mk_s6", ptr="mk_s6 *", len="uint64_t", cap="uint64_t")
record("mk_a4_mk_vec_mk_s6", data="mk_vec_mk_s6[4]")
record("mk_s4", f0="mk_a4_mk_vec_mk_s6")
record("mk_opt_mk_vec_uint8_t", tag="uint8_t", value="mk_vec_uint8_t")
record("mk_opt_uint64_t", tag="uint8_t", value="uint64_t")
record("mk_s0", f0="mk_s5", f1="mk_opt_mk_vec_uint8_t", f2="mk_box_mk_s0", f3="uint64_t")
record("mk_s2", f0="mk_s4", f1="mk_box_mk_s0")
record("mk_s7", sentinel="uint8_t")
record("mk_unit", sentinel="uint8_t")
for length in (1, 3, 5, 6, 7):
    record(f"mk_a{length}_uint8_t", data=f"uint8_t[{length}]")

# Anonymous union and variant records have no C typedef. Match both Clang
# spellings at the exact declarations shared by the two pinned process.c files.
for tag, line, payload in (
    ("mk_e8", 47, "mk_opt_mk_vec_uint8_t"), ("mk_e9", 53, "mk_unit"),
    ("mk_e10", 55, "uint8_t"), ("mk_e11", 69, "mk_vec_uint8_t"),
    ("mk_e12", 67, "uint64_t"), ("mk_e13", 65, "mk_s5"),
):
    record(tag+".u.v0", f0=payload)
    record(tag+".u.v1", f0="mk_s7")
    record(tag+".u", union=True, v0=tag+".u.v0", v1=tag+".u.v1")
    record(tag, tag="uint32_t", u=tag+".u")
    second = 40 + len(f"struct {{ {payload} f0; }} v0; ")
    for kind, column, suffix in (("union", 32, ".u"), ("struct", 40, ".u.v0"), ("struct", second, ".u.v1")):
        location = f"process.c:{line}:{column}"
        ALIASES[f"{kind} (unnamed {kind} at {location})"] = tag + suffix
        ALIASES[f"{kind} {tag}::(unnamed at {location})"] = tag + suffix

record("Block", ptr="void *", size="size_t", id="size_t", original="unsigned char[8]", claimed="int")
record("ArenaEvent", op="char", id="size_t", address="uintptr_t", size="size_t")
record("ArenaField", address="uintptr_t", bytes="unsigned char[24]")
record("Drop", id="size_t", during_call="int", payload="int")
record("Entry", key="size_t", value="size_t")
record("Chain", id="size_t", len="size_t", cap="size_t", entries="Entry[8]")
record("OutputChannel", tag="unsigned char", path="const char *", file="FILE *", opened="int",
       line="unsigned char[4096]", used="size_t")
record("Readback", path="const char *", tag="unsigned char", live="FILE *", reader="int", offset="off_t")


def c_type(name):
    if "." not in name:
        return name
    tag, path = name.split(".", 1)
    return f"__typeof__((({tag} *)0)->{path})"


def verify(directory: Path) -> int:
    """Append compiler checks in memory, using the actual includes in directory."""
    output = '#include "local_output_observe.c"' in (directory / "table_cases.c").read_text()
    readback = output and '#include "local_submission_observe.c"' in (directory / "local_output_observe.c").read_text()
    checks = []
    for name, obj in TYPES.items():
        if (name == "OutputChannel" and not output) or (name in ("Readback", "off_t") and not readback):
            continue
        target = c_type(name)
        checks.append(f"sizeof({target}) == {obj.size}")
        checks.append(f"_Alignof({target}) == {obj.alignment}")
        for field, qual, at in obj.members:
            checks.append(f"offsetof({target}, {field}) == {at}")
            checks.append(f"__builtin_types_compatible_p(__typeof__((({target} *)0)->{field}), {c_type(qual)})")
    assertions = "".join(f'_Static_assert({test}, "table layout");\n' for test in checks)
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS",
                    "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS", "-x", "c", "-fsyntax-only", "-"],
                   input='#include "table_cases.c"\n' + assertions, text=True, cwd=directory, check=True)
    return len(checks)
