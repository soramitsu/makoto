"""Match the /2 clock functions and their COFF imports to ClockMachine.lean."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from pe import MACHINES, require, span, unpack
from sdk_abi import WINDOWS


CLOCKS = {"steady": "mk_os_steady_ms", "ms": "mk_os_unix_ms", "seconds": "mk_os_unix_seconds"}


def sections(arch):
    """Read the length and packed bytes from the six cases of the Lean definition."""
    source = Path(__file__).with_name("ClockMachine.lean").read_text(encoding="utf-8")
    rows = re.findall(r"^  \| (true|false), \.(\w+) => \((\d+), (0x[0-9a-f]+)\)$", source, re.M)
    expected = {(arm, name) for arm in ("true", "false") for name in CLOCKS}
    require(len(rows) == len(expected) and {(arm, name) for arm, name, _, _ in rows} == expected,
            "missing or unexpected clock section")
    return {CLOCKS[name]: int(value, 16).to_bytes(int(length), "little")
            for arm, name, length, value in rows if (arm == "true") == (arch == "aarch64")}


def relocations(arch, name):
    steady = name == CLOCKS["steady"]
    target = "__imp_GetTickCount64" if steady else "__imp_GetSystemTimeAsFileTime"
    if arch == "aarch64":
        # PAGEBASE_REL21 and PAGEOFFSET_12L
        return [(4, 4, target), (8 if steady else 12, 7, target)]
    return [(6 if steady else 11, 4, target)]  # REL32


def check_object(arch, data):
    """Check complete function sections. No byte search or relocation masking."""
    machine, count, table, symbols, opt = unpack("HH4xIIH", data, 0)
    require(machine == MACHINES[arch] and opt == 0 and table >= 20 + 40 * count,
            "wrong services object layout")
    strings = table + 18 * symbols
    size, = unpack("I", data, strings)
    names = span(data, strings, size)
    entries = {}
    index = 0
    while index < symbols:
        label, value, section, kind, storage, aux = unpack("8sIhHBB", data, table + index * 18)
        if label[:4] == bytes(4):
            offset = int.from_bytes(label[4:], "little")
            end = names.find(b"\0", offset)
            require(4 <= offset < end, "bad COFF symbol name")
            label = names[offset:end]
        entries[index] = (label.rstrip(b"\0").decode("ascii"), value, section, kind, storage, aux)
        index += 1 + aux
    require(index == symbols, "invalid COFF auxiliary records")
    expected = sections(arch)
    seen = set()
    for name, value, section, kind, storage, aux in entries.values():
        if name not in expected:
            continue
        require((value, kind, storage, aux) == (0, 32, 2, 0) and 1 <= section <= count and name not in seen,
                f"unexpected definition of {name}")
        seen.add(name)
        label, length, start, rel, n, flags = unpack("8s8xIII4xH2xI", data, 20 + 40 * (section - 1))
        text = 0x60301020 if arch == "aarch64" else 0x60501020
        require(label == b".text\0\0\0" and flags == text and span(data, start, length) == expected[name],
                f"{name} differs from the checked instructions")
        actual = []
        for i in range(n):
            pos, ref, tag = unpack("IIH", data, rel + 10 * i)
            require(ref in entries and entries[ref][1:] == (0, 0, 0, 2, 0), f"{name} expects an external import")
            actual.append((pos, tag, entries[ref][0]))
        require(actual == relocations(arch, name), f"wrong {name} import relocation")
    require(seen == expected.keys(), "missing clock functions")


def compile_object(clang, arch):
    recipe = WINDOWS.with_suffix(".rs").read_text(encoding="utf-8")

    def flags(name):
        match = re.search(rf"const {name}: &\[&str\] = &\[([^\]]+)\];", recipe)
        require(match and re.fullmatch(r'(?:\s*"[^"]+",)+\s*', match[1]), f"expected literal {name}")
        return re.findall(r'"([^"]+)"', match[1])

    march = "armv8-a" if arch == "aarch64" else "x86-64"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copytree(WINDOWS / "include", root / "include")
        shutil.copyfile(WINDOWS.parents[1] / "rt_abi.h", root / "include/rt_abi.h")
        for header in ("fs.h", "net.h", "scheduler.h"):
            shutil.copyfile(WINDOWS / header, root / "include" / header)
        shutil.copyfile(WINDOWS / "services.c", root / "services.c")
        subprocess.run([clang, *flags("COMMON_CLANG"), "-target", f"{arch}-pc-windows-msvc",
                        f"-march={march}", *flags("C_FLAGS"), "-MD", "-MF", "services.d", "-MT",
                        "program.o", "-c", "services.c", "-o", "services.obj"], cwd=root, check=True, timeout=60)
        return (root / "services.obj").read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=MACHINES, required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    args = parser.parse_args()
    try:
        check_object(args.architecture, compile_object(args.clang.resolve(), args.architecture))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"clock check failed: {error}\n")
    print(f"{args.architecture} matched all three service clock functions and both Windows imports")
