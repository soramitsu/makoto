#!/usr/bin/env python3
"""Independent input check for the retained collected-first chain images.

Read snapshots as data. No audit generator, application code, .olean,
loader or disassembler is imported or run. This narrow reader accepts only
the pinned ARM64 links, their actual classic dyld format and one restricted
Lean data module. Check the proof itself separately with Lean and leanchecker.

The outer pins establish file identity. The linker's ad hoc signature supplies
page integrity only. The real loader, imported code and runtime changes to
address mappings remain outside this static check.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import struct

BASE = 1 << 32
PAGE = 4096
PRIMARY = "b4199e4afda2724dc80dbb2f1f7f5562a9a0cc3a167855d5a600a8e22bce6052"
REPEAT = "ef043f1f1f51f45bef27c17fa5f2a690fd10e7f16fe32a7eeaacba215958cfe8"
REPLICAS = (
    # New 120-pair and 600-pair timing archives, with their own debug paths.
    "7123d8199dfa9027c6ae66dab9e3f5082f1f2413c649c5332f0f6217dbbef237",
    "540baa65c7e5b3186408b11f52c4d13dcf30a456697ee5fba4f162d040df3732",
    "d764b1e9d54ac956c3c78505f0dc186e209714a72ace2af004eae4864bfb95b2",
    "cb78947e9f613b4a81e0a404f5eee688d07b5ab5e1af1df242cc327421046d60",
    "db4d10d0c41c8e5955b573664ec532250382f71970189bf0c4eb774af7f3183c",
    "e32537940266419df6b651fd7c69c61044eb6807b0a9b1d3fe60a3944db9b60a",
)
REGIONS = {
    "closure": (b"__RNCNvNtCshXqY3UYjyfD_4main6corpus3runs_0B5_", 0x3080, 281),
    "adapter": (b"__RNvNtNtCshXqY3UYjyfD_4main6corpus3ffi12record_batch", 0x1098c, 77),
    "batch": (b"_makoto_23niue_fee_reconciliation_14reconciliation_record_batch", 0x449d0, 989),
    "panic": (b"__RINvNtCsgtPOCBgevO_4core9panicking13assert_failedTyhEBL_ECshXqY3UYjyfD_4main",
              0x45b78, 9),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def snapshot(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= limit, "file size or type")
        data = f.read(limit + 1)
    require(len(data) == info.st_size, "short or changed file")
    return data


def words(data, pos, n):
    return struct.unpack_from(f"<{n}I", data, pos)


def check_signature(data, limit, *, executable_size=0x49920):
    """Check the exact single-CodeDirectory superblob and every covered byte."""
    sig = data[limit:]
    slots = (limit + PAGE - 1) // PAGE
    size = 120 + slots * 32
    require(len(sig) == size and struct.unpack_from(">5I", sig) ==
            (0xfade0cc0, size-4, 1, 0, 20) and sig[-4:] == bytes(4), "signature container")
    cd = sig[20:-4]
    # v20400, linker-signed ad hoc, zero special slots, SHA-256, pageShift 12.
    # No scatter vector, subsidiary blobs, team ID or 64-bit override.
    require(struct.unpack_from(">9I4B4I4Q", cd) == (
        0xfade0c02, len(cd), 0x20400, 0x20002, 96, 88, 0, slots, limit, 32, 2, 0, 12,
        0, 0, 0, 0, 0, 0, executable_size, 1) and cd[88:96] == b"measure\0" and
        len(cd) == 96 + 32*slots, "CodeDirectory layout")
    for i in range(slots):
        digest = sha256(data[i*PAGE:min((i+1)*PAGE, limit)]).digest()
        require(digest == cd[96+32*i:128+32*i], f"code slot {i}")
    return {"code_directory_sha256": sha256(cd).hexdigest(),
            "signed_bytes": limit, "signed_pages": slots}


# Clock archives are ordered as original/rebuild, replication/rebuild
# followed by the 600-pair and final 120-pair studies. Check the entire file in addition
# to compare_images, which checks the sections and resolved batch call.
SLICES = (
    "7f44b0875c5e6442d0bce1e7eb8da890e3297ac2fb227d755a56103acc426f31",
    "1368460793b231e2997afdd7906869bfcd10bd3f3bb71c52c39163d51f9cf897",
    "af640e99bd1c141b4c8ef819edb77f9f1d4ad7029f444ac28806fbe4b232c3ba",
    "a6bedb66d85dbf97b0430d7159d43ba318402cfc792f6f02358df897f7c2a6b4",
    "65f8aaac67ba55749f16ee79bbf96820896eee413eadf6bd6e414da5b2d7c212",
    "fb25f0866d075d20b1fac8b661bc1839e1ebb14d375a27cdd3456b2fac8162db",
    "c55e25d257054afff8bba6104960c60cf3c441dc36908bf59ddc8c5ff39f26d0",
    "cb2c1f45c2affcee07d62ee20beabc80754238c804736e3732f63768fac56e13",
)


def slice_links(paths):
    reports = []
    for path, pin in zip(paths, SLICES, strict=True):
        data = snapshot(path, 444904)
        require(len(data) == 444904 and words(data, 0, 8) ==
                (0xfeedfacf, 0x100000c, 0, 2, 17, 2024, 0xa00085, 0), "slice format")
        require(words(data, 2040, 4) == (29, 16, 441328, 3576) and
                words(data, 1928, 6) == (0x80000028, 24, 27236, 0, 0, 0), "slice entry or limit")
        require(all(words(data, pos+56, 2) == (prot, prot)
                    for pos, prot in ((32, 0), (104, 5), (816, 3), (1048, 3), (1600, 1))),
                "slice segment permissions")
        signature = check_signature(data, 441328, executable_size=238536)
        require(sha256(data).hexdigest() == pin, "slice identity")
        reports.append(dict(image_sha256=pin, **signature))
    return reports


def check_layout(data):
    """Profile every mapping and command. The sole executable segment is RX."""
    require(len(data) in (537368, 537384), "image length")
    require(words(data, 0, 8) == (0xfeedfacf, 0x100000c, 0, 2, 17, 2024, 0xa00085, 0),
            "thin ARM64 executable")
    limit = len(data) - 4312
    # Each segment's offsets, VM ranges and both protection masks are fixed.
    segments = [
        (b"__PAGEZERO", 0, BASE, 0, 0, 0, 0, 0),
        (b"__TEXT", BASE, 0x5c000, 0, 0x5c000, 5, 8, 0),
        (b"__DATA_CONST", BASE+0x5c000, 0x4000, 0x5c000, 0x4000, 3, 2, 16),
        (b"__DATA", BASE+0x60000, 0x4000, 0x60000, 0x4000, 3, 6, 0),
        (b"__LINKEDIT", BASE+0x64000, 0x20000, 0x64000, len(data)-0x64000, 1, 0, 0),
    ]
    # (section, relative address, size, alignment exponent, flags, indirect index, stride)
    sections = iter([
        (b"__text", 2104, 0x49920, 2, 0x80000400, 0, 0),
        (b"__stubs", 303448, 864, 2, 0x80000408, 0, 12),
        (b"__stub_helper", 304312, 888, 2, 0x80000400, 0, 0),
        (b"__gcc_except_tab", 305200, 0x161c, 2, 0, 0, 0),
        (b"__const", 310864, 0x3d58, 4, 0, 0, 0),
        (b"__cstring", 326568, 0x2358, 0, 2, 0, 0),
        (b"__unwind_info", 335616, 0x1250, 2, 0, 0, 0),
        (b"__eh_frame", 340304, 0x6898, 3, 0x6800000b, 0, 0),
        (b"__const", 376832, 0x2508, 3, 0, 0, 0),
        (b"__got", 386312, 16, 3, 6, 72, 0),
        (b"__la_symbol_ptr", 393216, 576, 3, 7, 74, 0),
        (b"__data", 393792, 2496, 3, 0, 0, 0),
        (b"__thread_vars", 396288, 120, 3, 0x13, 0, 0),
        (b"__thread_data", 396408, 32, 3, 0x11, 0, 0),
        (b"__thread_bss", 396440, 40, 3, 0x12, 0, 0),
        (b"__bss", 396480, 152, 3, 1, 0, 0),
    ])
    p = 32
    for name, addr, size, off, extent, prot, count, flags in segments:
        require(struct.unpack_from("<II16s4Q4I", data, p) == (
            25, 72+80*count, name.ljust(16, b"\0"), addr, size, off, extent,
            prot, prot, count, flags), "segment mapping")
        p += 72
        for _ in range(count):
            section, pos, length, align, attr, idx, stride = next(sections)
            fileoff = 0 if attr in (1, 0x12) else pos
            require(struct.unpack_from("<16s16sQQ8I", data, p) == (
                section.ljust(16, b"\0"), name.ljust(16, b"\0"), BASE+pos, length,
                fileoff, align, 0, 0, attr, idx, stride, 0), "section mapping")
            p += 80
    require(p == 1672 and words(data, p, 12) == (0x80000022, 48, 409600, 184, 409784, 56,
            0, 0, 409840, 1576, 411416, 288), "dyld ranges")
    strings = words(data, 1740, 1)[0]
    require(words(data, 1720, 5) == (2, 24, 412600, 3029, 461648) and
            strings in (71400, 71408, 71416) and ((461648+strings+15) & ~15) == limit and
            not any(data[461648+strings:limit]), "symbol ranges")
    require(words(data, 1744, 20) == (11, 80, 0, 2945, 2945, 10, 2955, 74, 0, 0,
            0, 0, 0, 0, 461064, 146, 0, 0, 0, 0), "dynamic symbols")
    require(words(data, 1824, 3) == (14, 32, 12) and data[1836:1856] ==
            b"/usr/lib/dyld".ljust(20, b"\0") and words(data, 1856, 2) == (27, 24),
            "dynamic linker")
    require(words(data, 1880, 12) == (50, 32, 1, 0xb0000, 0x1b0200, 1, 3, 0x69e20100,
            42, 16, 0, 0), "build commands")
    require(words(data, 1928, 6) == (0x80000028, 24, 76444, 0, 0, 0), "entry point")
    require(words(data, 1952, 6) == (12, 56, 24, 2, 0x54f2803, 0x10000) and
            data[1976:2008] == b"/usr/lib/libSystem.B.dylib".ljust(32, b"\0"), "libSystem")
    require(words(data, 2008, 12) == (38, 16, 411704, 896, 41, 16, 412600, 0,
            29, 16, limit, 4312) and not any(data[2056:2104]), "linkedit commands")
    return strings, limit


class Stream:
    """Bounded reader for this executable's short ULEB and string operands."""
    def __init__(self, data, start=0):
        self.data = data
        self.pos = start

    def byte(self):
        require(self.pos < len(self.data), "truncated stream")
        self.pos += 1
        return self.data[self.pos - 1]

    def uleb(self):
        n = 0
        for shift in (0, 7, 14):
            b = self.byte()
            n |= (b & 127) << shift
            if b < 128:
                require(not shift or b, "nonminimal ULEB")
                return n
        raise ValueError("oversized ULEB")

    def name(self):
        end = self.data.find(b"\0", self.pos, self.pos+128)
        require(end > self.pos, "missing symbol")
        n = self.data[self.pos:end]
        self.pos = end + 1
        return n

    def finish(self):
        require(not any(self.data[self.pos:]), "unexpected trailing stream data")


def exports(trie):
    """Traverse terminal addresses relative to the mach_header."""
    todo = [(0, b"")]
    visited = set()
    out = {}
    while todo:
        off, prefix = todo.pop()
        require(off not in visited and len(prefix) < 128, "export trie cycle or alias")
        visited.add(off)
        r = Stream(trie, off)
        size = r.uleb()
        if size:
            end = r.pos + size
            require(r.uleb() == 0 and prefix not in out, "unexpected export flags or duplicate")
            out[prefix] = r.uleb()
            require(r.pos == end, "export record length")
        for _ in range(r.byte()):
            label = r.name()
            todo.append((r.uleb(), prefix + label))
    return out


def symbols(data, strings):
    pool = data[461648:461648+strings]
    start = Stream(data[411704:412600])
    offsets = []
    pos = 0
    while delta := start.uleb():
        pos += delta
        require(2104 <= pos < 303448 and pos % 4 == 0, "function start")
        offsets.append(pos)
    start.finish()
    require(len(offsets) == 562, "function count")
    functions, public, imports = {}, {}, {}
    for index in range(3029):
        off, kind, section, flags, address = struct.unpack_from("<IBBHQ", data, 412600+16*index)
        require(0 < off < len(pool) and (off == 1 or pool[off-1] == 0), "symbol index")
        end = pool.find(b"\0", off)
        require(end >= off, "symbol terminator")
        name = pool[off:end]
        if index >= 2955:
            require((kind, section, flags, address) == (1, 0, 256, 0) and name, "import ordinal")
            imports[index] = name
        elif index >= 2945:
            require((kind, section) == (15, 1), "external definition")
            public[name] = address - BASE
        if kind in (14, 15, 30) and section == 1 and name != b"__mh_execute_header":
            require(name not in functions, "duplicate function")
            functions[name] = address - BASE
    require(len(imports) == len(set(imports.values())) == 74, "import names")
    require(len(public) == 10 and exports(data[411416:411704]) == public, "export trie")
    require(sorted(functions.values()) == offsets and functions.get(b"_main") == 76444,
            "function boundaries")
    successors = dict(zip(offsets[:-1], offsets[1:], strict=True))
    bodies = {}
    for label, (name, off, count) in REGIONS.items():
        require(functions.get(name) == off and successors.get(off) == off + 4*count,
                "linked symbol")
        bodies[label] = data[off:off+4*count]
    return offsets, imports, bodies


def pointer(data, offset):
    return struct.unpack_from("<Q", data, offset)[0]


def rebases(data, functions):
    """Recover every written slot and the unslid target of every local pointer."""
    r = Stream(data[409600:409784])
    require(r.byte() == 0x11, "rebase type")
    slot = 0
    targets = {}
    while op := r.byte():
        if op in (0x22, 0x23):
            slot = (0x5c000 if op == 0x22 else 0x60000) + r.uleb()
            continue
        if op >> 4 == 4:
            slot += 8 * (op & 15)
            continue
        if op >> 4 == 5:
            count, skip = op & 15, 0
        elif op == 0x60:
            count, skip = r.uleb(), 0
        elif op == 0x70:
            count, skip = 1, r.uleb()
        elif op == 0x80:
            count, skip = r.uleb(), r.uleb()
        else:
            raise ValueError("rebase opcode")
        require(0 < count <= 636 and skip % 8 == 0, "rebase run")
        for _ in range(count):
            require(slot % 8 == 0 and (376832 <= slot <= 386312 or 393216 <= slot < 393792)
                    and slot not in targets, "rebase destination")
            value = pointer(data, slot) - BASE
            if slot >= 393216:
                require(value == 304312 + 24 + 12*((slot-393216)//8), "lazy helper address")
            else:
                require(value in functions or 310864 <= value < 335616 or 376832 <= value < 386312,
                        "rebase target")
            targets[slot] = value
            slot += 8 + skip
    r.finish()
    require(len(targets) == 636 and targets.get(386312) == 0x21150, "rebase coverage")
    return targets


def fixups(data, functions, imports):
    """Check the correspondence of classic dyld streams and indirect pointers.

    These certificates use exactly one imported library. A lazy slot is
    rebased to a local helper before it can be bound to an imported symbol.
    Eager slots have no rebase. No imports are executed or resolved.
    """
    local = rebases(data, set(functions))
    indirect = words(data, 461064, 146)
    require(indirect[72:74] == (0x80000000, 3028) and indirect[:72] == indirect[74:],
            "indirect symbol table")
    # Two external symbols are eagerly bound. The first four TLV pointers
    # use DO_BIND_ULEB_TIMES_SKIPPING_ULEB. The fifth uses DO_BIND.
    r = Stream(data[409784:409840])
    require(r.byte() == 0x11 and r.byte() == 0x40 and r.name() == imports[2975] ==
            b"__tlv_bootstrap" and r.byte() == 0x51 and r.byte() == 0x73 and
            r.uleb() == 3072 and r.byte() == 0xc0 and r.uleb() == 4 and r.uleb() == 16 and
            r.byte() == 0x90 and r.byte() == 0x40 and r.name() == imports[3028] ==
            b"dyld_stub_binder" and r.byte() == 0x72 and r.uleb() == 9488 and
            r.byte() == 0x90 and r.byte() == 0, "eager binding")
    r.finish()
    eager = {396288 + 24*i for i in range(5)} | {386320}
    require(eager.isdisjoint(local) and all(pointer(data, a) == 0 for a in eager), "eager slot")

    r = Stream(data[409840:411416])
    lazy = set()
    for i, ordinal in enumerate(indirect[:72]):
        cursor = r.pos
        slot = 393216 + 8*i
        require(slot in local and ordinal in imports and ordinal not in lazy and
                r.byte() == 0x73 and r.uleb() == 8*i and r.byte() == 0x11 and
                r.byte() == 0x40 and r.name() == imports[ordinal] and
                r.byte() == 0x90 and r.byte() == 0, "lazy binding")
        lazy.add(ordinal)
        # ADRP X16, __la_symbol_ptr@PAGE, then scaled LDR X16 and BR X16.
        require(words(data, 303448+12*i, 3) == (0xd00000b0, 0xf9400210 + (i << 10),
                0xd61f0200), "lazy stub")
        # LDR W16, +8 and a backward branch to the shared helper.
        helper = local[slot]
        branch = 0x14000000 | (((304312 - (helper+4)) // 4) & 0x3ffffff)
        require(words(data, helper, 3) == (0x18000050, branch, cursor), "lazy helper")
    r.finish()
    require(lazy | {2975, 3028} == set(imports), "unbound imports")
    return {"rebases": len(local), "eager": len(eager), "lazy": len(lazy),
            "distinct_slots": len(local)+len(eager)}


def check_lean(source, data, bodies):
    """Consume the entire restricted module, including every branch condition.

    Each leaf supplies the little-endian integer for one disjoint singleton
    range of indices. The outer else makes every index past the file zero.
    Reject trailing terms, missing high bytes and noncanonical literals.
    """
    p = 0

    def eat(s):
        nonlocal p
        require(source.startswith(s, p), "Lean grammar or page index")
        p += len(s)

    def recover(lo, hi):
        nonlocal p
        if hi == lo+1:
            eat(b"0x")
            n = min(PAGE, len(data)-PAGE*lo)
            digits = source[p:p+2*n]
            p += 2*n
            require(re.fullmatch(rb"[0-9a-f]+", digits), "Lean page literal")
            return int(digits, 16).to_bytes(n, "little")
        mid = (lo+hi)//2
        eat(f"(if index < {mid} then ".encode())
        left = recover(lo, mid)
        eat(b" else ")
        right = recover(mid, hi)
        eat(b")")
        return left + right

    pages = (len(data)+PAGE-1)//PAGE
    eat(b"import Std\nnamespace NiuePay.Mach\nset_option maxRecDepth 16384\n"
        b"set_option maxHeartbeats 8000000\n")
    eat(f"def length : Nat := {len(data)}\n".encode())
    eat(f"def pages (index : Nat) : Nat := if index < {pages} then ".encode())
    require(recover(0, pages) == data, "Lean page bytes")
    eat(b" else 0\n")
    for label in ("closure", "adapter", "batch"):
        eat(f"def {label}Words : List Nat := [".encode())
        end = source.find(b"]", p)
        require(end > p, "Lean instruction list")
        nums = source[p:end].split(b", ")
        require(len(nums)*4 == len(bodies[label]) and all(
            re.fullmatch(rb"0x(?:0|[1-9a-f][0-9a-f]{0,7})", s) for s in nums),
            "Lean instruction literal")
        require(b"".join(int(s, 16).to_bytes(4, "little") for s in nums) == bodies[label],
                "Lean instruction bytes")
        p = end
        eat(b"]\n")
    eat(b"end NiuePay.Mach\n")
    require(p == len(source), "Lean suffix")
    return {"literal_pages": pages, "module_sha256": sha256(source).hexdigest()}


def verify(data):
    strings, limit = check_layout(data)
    starts, imports, bodies = symbols(data, strings)
    report = {"image_sha256": sha256(data).hexdigest(), "image_bytes": len(data),
              "functions": len(starts), "imports": len(imports), "sections": 16,
              "fixups": fixups(data, starts, imports), **check_signature(data, limit)}
    return report, bodies


def controls(data, source, bodies):
    """Require each local check to fail before comparing any whole-image pin."""
    rejected = {}

    def reject(label, expected, check, *args):
        try:
            check(*args)
        except ValueError as error:
            if str(error) == expected:
                rejected[label] = expected
                return
            raise ValueError(f"{label} failed for an unexpected reason") from error
        raise ValueError(f"control accepted: {label}")

    for label, off, mask, reason in [
            ("foreign cpu", 4, 1, "thin ARM64 executable"),
            ("writable text", 160, 2, "segment mapping"),
            ("executable data", 1108, 4, "segment mapping"),
            ("aliased section", 304, 4, "section mapping"),
            ("section relocation", 236, 1, "section mapping"),
            ("hidden weak bind", 1696, 1, "dyld ranges"),
            ("changed dyld", 1845, 1, "dynamic linker"),
            ("changed library", 1989, 1, "libSystem"),
            ("changed entry", 1936, 4, "entry point"),
            ("caller address", 412848, 4, "function boundaries"),
            ("batch export", 411461, 4, "export trie"),
            ("import library", 459887, 1, "import ordinal"),
            ("rebase text segment", 409601, 3, "rebase opcode"),
            ("unaligned fixup", 409602, 1, "rebase destination"),
            ("pointer outside mappings", 376839, 1, "rebase target"),
            ("wrong helper", 393216, 4, "lazy helper address"),
            ("wrong stub slot", 303453, 4, "lazy stub"),
            ("wrong helper index", 304344, 1, "lazy helper"),
            ("wrong TLV count", 409807, 1, "eager binding"),
            ("duplicate lazy slot", 409859, 8, "lazy binding"),
            ("wrong import", 409845, 1, "lazy binding"),
            ("wrong indirect symbol", 461064, 1, "indirect symbol table"),
            ("signature blob", 533063, 1, "signature container"),
            ("signature padding", len(data)-1, 1, "signature container"),
            ("short code limit", 533111, 1, "CodeDirectory layout"),
            ("first page hash", 533172, 1, "code slot 0"),
            ("batch instruction", 0x449d0, 1, "code slot 68"),
            ("last page hash", len(data)-5, 1, "code slot 130")]:
        change = bytearray(data)
        change[off] ^= mask
        reject(label, reason, verify, bytes(change))

    def lean(label, altered, reason):
        reject(label, reason, check_lean, altered, data, bodies)

    for label, old, new, error in [
            ("length", b"537368", b"537369", "Lean grammar or page index"),
            ("branch", b"index < 66 then", b"index < 65 then", "Lean grammar or page index"),
            ("batch word", b"0xaa0103e9", b"0xaa0103e8", "Lean instruction bytes")]:
        require(old in source, "missing " + label)
        # Word controls edit only the code lists, never a numeral inside a page.
        pos = source.index(old, source.index(b"def batchWords") if label == "batch word" else 0)
        lean(label, source[:pos]+new+source[pos+len(old):], error)
    i = source.index(b"0x") + 2
    lean("page bytes", source[:i]+bytes([source[i] ^ 1])+source[i+1:], "Lean page bytes")
    lean("additional declarations", source+b"def extra := 0\n", "Lean suffix")
    return rejected


def audit(image, repeat, proof, replicas=(), *, mutations=False):
    """Use the original Lean input and require equality of all runtime sections.

    Each file's whole digest, code slots and symbol records are checked
    independently. Compare even the segment padding and dyld streams, while
    permitting per-link UUIDs, debug paths and signature metadata.
    """
    source = snapshot(Path(proof)/"LinkedMachImage.lean", 1_200_000)
    primary = snapshot(image, 0x84000)
    report, bodies = verify(primary)
    require(report["image_sha256"] == PRIMARY, "primary identity")
    result = {"image_sha256": PRIMARY, "images": [report],
              **check_lean(source, primary, bodies),
              **{label+"_sha256": sha256(raw).hexdigest() for label, raw in bodies.items()}}
    require(len(replicas) <= len(REPLICAS), "too many timing archives")
    expected = (REPEAT, *REPLICAS[:len(replicas)])
    for pin, path in zip(expected, (repeat, *replicas), strict=True):
        other = snapshot(path, 0x84000)
        checks, regions = verify(other)
        digest = checks["image_sha256"]
        require(digest == pin, "repeat identity or order")
        require(primary[2056:412600] == other[2056:412600] and bodies == regions,
                "changed executable, data or dyld streams")
        result["images"].append(checks)
    if mutations:
        result["rejected"] = controls(primary, source, bodies)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("image", "repeat", "proof"):
        parser.add_argument("--"+flag, type=Path, required=True)
    parser.add_argument("--replica", dest="replicas", action="append", default=[], type=Path)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

