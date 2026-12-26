"""Bind /2 mk_rt_yield, its imports and worker storage to SchedulerMachine.lean."""

import argparse
from pathlib import Path
import re
import subprocess

from clocks import compile_object
from pe import MACHINES, require, span, unpack


def code_section(arch):
    source = Path(__file__).with_name("SchedulerMachine.lean").read_text(encoding="utf-8")
    arm = str(arch == "aarch64").lower()
    rows = re.findall(rf"^  \| {arm} => \((\d+), (0x[0-9a-f]+)\)$", source, re.M)
    require(len(rows) == 1, "missing or ambiguous Lean code section")
    length, value = rows[0]
    return int(value, 16).to_bytes(int(length), "little")


def relocations(arm):
    release = "__imp_ReleaseSemaphore"
    pause = "__imp_Sleep"
    wait = "__imp_WaitForSingleObject"
    if arm:
        # PAGEBASE_REL21, PAGEOFFSET_12L and BRANCH26. X19 survives the
        # calls and is used again for the second load of workers.
        return [(4, 4, "_MergedGlobals"), (8, 7, "_MergedGlobals"),
                (16, 4, release), (28, 7, release), (40, 4, pause), (48, 7, pause),
                (56, 7, "_MergedGlobals"), (64, 4, wait), (72, 7, wait), (96, 3, "exit")]
    return [(7, 4, "workers"), (26, 4, release), (38, 4, pause),
            (45, 4, "workers"), (61, 4, wait), (80, 4, "exit")]


def check_object(arch, data):
    arm = arch == "aarch64"
    machine, count, table, symbols, opt = unpack("HH4xIIH", data, 0)
    require(machine == MACHINES[arch] and opt == 0 and table >= 20 + 40 * count,
            "wrong services object layout")
    strings = table + 18 * symbols
    size, = unpack("I", data, strings)
    names = span(data, strings, size)
    refs = relocations(arm)
    wanted = {"mk_rt_yield", "workers"} | {name for _, _, name in refs}
    found = {}
    index = 0
    while index < symbols:
        label, value, section, kind, storage, aux = unpack("8sIhHBB", data, table + index * 18)
        if label[:4] == bytes(4):
            offset = int.from_bytes(label[4:], "little")
            end = names.find(b"\0", offset)
            require(4 <= offset < end, "bad COFF symbol name")
            label = names[offset:end]
        name = label.rstrip(b"\0").decode("ascii")
        if name in wanted:
            require(name not in found and not aux, f"ambiguous symbol {name}")
            found[name] = index, value, section, kind, storage
        index += 1 + aux
    require(index == symbols and found.keys() == wanted, "missing or malformed scheduler symbols")

    def definition(name, expected):
        _, value, section, kind, storage = found[name]
        require(1 <= section <= count and (value, kind, storage) == expected, f"wrong {name} definition")
        return unpack("8s8xIII4xH2xI", data, 20 + 40 * (section-1))

    bss, size, start, _, n, flags = definition("workers", (72 if arm else 0, 0, 3))
    require(bss == b".bss\0\0\0\0" and size >= (80 if arm else 8) and not start and not n
            and flags == (0xc0501080 if arm else 0xc0401080), "wrong worker handle storage")
    if arm:
        definition("_MergedGlobals", (0, 0, 3))
        require(found["_MergedGlobals"][2] == found["workers"][2], "wrong merged workers base")
    label, size, start, rel, n, flags = definition("mk_rt_yield", (0, 32, 2))
    require(label == b".text\0\0\0" and flags == (0x60301020 if arm else 0x60501020)
            and span(data, start, size) == code_section(arch), "wrong mk_rt_yield instructions")
    require(n == len(refs), "wrong scheduler relocation count")
    for i, (offset, tag, name) in enumerate(refs):
        index, *info = found[name]
        if name not in ("workers", "_MergedGlobals"):
            require(info == [0, 0, 0, 2], f"expected external symbol {name}")
        require(unpack("IIH", data, rel + 10*i) == (offset, index, tag), f"wrong {name} relocation")
    return start, size, rel, n


def mutations(arch, data):
    start, size, rel, n = check_object(arch, data)
    edits = [*range(start, start + size)]
    edits += [rel + 10*i + field for i in range(n) for field in (0, 4, 8)]
    for offset in edits:
        changed = bytearray(data)
        changed[offset] ^= 1
        try:
            check_object(arch, bytes(changed))
        except ValueError:
            continue
        raise ValueError(f"accepted changed scheduler object at {offset}")
    return len(edits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=MACHINES, required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    args = parser.parse_args()
    try:
        count = mutations(args.architecture, compile_object(args.clang.resolve(), args.architecture))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"scheduler COFF check failed: {error}\n")
    print(f"{args.architecture} matched mk_rt_yield, worker storage and all relocations, rejected {count} edits")
