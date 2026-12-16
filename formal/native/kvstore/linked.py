"""Read one unrelocated Darwin ARM64 kvstore process image, including its stubs.

Apple LLVM supplies the instruction semantics' input, dyld_info the linked
import names. Neither tool executes the image. The general Norito Image
reader requires classic relocations; this executable uses chained fixups.
"""
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import Image, require, span, unpack


def tool(*args):
    return subprocess.check_output(["/usr/bin/xcrun", *args], text=True).splitlines()


class StoreImage:
    # Share only the file-backed segment and section checks with macho.Image.
    def __init__(self, path):
        self.data = Path(path).read_bytes()
        magic, cpu, subtype, kind, count, size, _, _ = unpack("8I", self.data)
        require((magic, cpu, subtype & 0xffffff, kind) == (0xfeedfacf, 0x100000c, 0, 2),
                "expected an arm64 Mach-O executable")
        commands = span(self.data, 32, size)
        self.segments, self.sections = [], []
        offset, entry = 0, None
        for _ in range(count):
            tag, length = unpack("II", commands, offset)
            require(length >= 8 and not length % 8, "bad load command")
            cmd = span(commands, offset, length)
            if tag == 0x19:
                Image._segment(self, cmd)
            elif tag == 0x80000028:  # LC_MAIN
                require(entry is None and length == 24, "ambiguous entry")
                entry, = unpack("Q", cmd, 8)
            offset += length
        require(offset == size and entry is not None, "missing entry or extra header bytes")
        _, base, _, start, _, maximum, protection = Image._segment_named(self, "__TEXT")
        require(start == 0 and protection == maximum == 5, "expected read/execute text")
        self.entry = base + entry
        self.text = Image._section(self, "__TEXT", "__text")
        self.stubs = Image._section(self, "__TEXT", "__stubs")
        got = Image._section(self, "__DATA_CONST", "__got")
        self.constants = {}
        for name in ("__const", "__cstring"):
            part = Image._section(self, "__TEXT", name)
            self.constants[part.addr] = bytes(span(self.data, part.offset, part.size))
        require(all(s.backed for s in self.sections), "unexpected zero-fill section")
        self.imports = {}
        for line in tool("dyld_info", "-fixups", path):
            m = re.fullmatch(r"\s*__DATA_CONST\s+__got\s+(0x\w+)\s+bind\s+libSystem/(_\w+)\s*", line)
            if m:
                address = int(m[1], 0)
                require(address not in self.imports, "duplicate binding")
                self.imports[address] = m[2]
            elif line.lstrip().startswith("__"):
                raise ValueError(f"unsupported binding {line}")
        require(set(self.imports) == set(range(got.addr, got.addr + got.size, 8)), "incomplete GOT")
        self.decode(path)

    def decode(self, path):
        """Check the entire LLVM listing against both executable sections."""
        words = {}
        for part in (self.text, self.stubs):
            for i in range(0, part.size, 4):
                words[part.addr + i] = unpack("I", self.data, part.offset + i)[0]
        self.code, self.symbols = {}, {}
        for line in tool("llvm-objdump", "--disassemble", path):
            if m := re.fullmatch(r"([0-9a-f]+) <(.+)>:", line):
                self.symbols[m[2]] = int(m[1], 16)
            if m := re.fullmatch(r"([0-9a-f]+):\s+([0-9a-f]{8})\s+([\w.]+)(.*)", line):
                pc = int(m[1], 16)
                require(words.pop(pc, None) == int(m[2], 16), f"wrong instruction at {pc:#x}")
                operands = m[4].partition(";")[0].partition("<")[0].strip()
                # Leave [base, offset] together as one operand.
                args = re.split(r",\s*(?![^\[]*\])", operands) if operands else []
                self.code[pc] = (m[3], args)
        require(not words and self.entry == self.symbols.get("_main"), "incomplete listing or bad entry")
        require(Path(path).read_bytes() == self.data, "image changed while decoding")

    def function(self, pc):
        return max((addr, name) for name, addr in self.symbols.items() if addr <= pc)[1]
