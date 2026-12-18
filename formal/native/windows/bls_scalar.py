"""Locate the audited blst scalar predicate in an already verified crypto release."""

import struct

if __package__:
    from .pe import MACHINES, require, span, unpack
else:
    from pe import MACHINES, require, span, unpack


ORDER = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

# The two relocation-free check_mod_256 routines in blst/build/win64/add_mod_256-*.asm.
# Only the assembler routine has fixed bytes. Its callers and addresses can move.
CODE = {
    "x86_64": bytes.fromhex(
        "f30f1efa 48897c2408 4889742410 4c8bdc 488bf9 488bf2 "  # ABI prologue
        "488b07 4c8b4f08 4c8b5710 4c8b5f18 4c8bc0 "              # four limbs
        "490bc1 490bc2 490bc3 "                                    # OR all limbs
        "4c2b06 4c1b4e08 4c1b5610 4c1b5e18 481bf6 "             # SUB, SBB x3, SBB mask
        "48c7c201000000 4883f800 480f45c2 4823c6 "              # 1 if nonzero, AND mask
        "488b7c2408 488b742410 f3c3"),
    "aarch64": struct.pack(
        "<17I",
        0xA9402408, 0xA9412C0A, 0xA9401424, 0xA9411C26,       # LDP x4
        0xEB04011F, 0xFA05013F, 0xAA090108, 0xFA06015F,       # CMP, SBCS, ORR, SBCS
        0xAA0A0108, 0xFA07017F, 0xAA0B0108, 0xDA1F03E1,       # ORR, SBCS, ORR, NGC mask
        0xF100011F, 0xD2800020, 0x9A9F1000, 0x8A010000,       # CMP, MOV, CSEL, AND
        0xD65F03C0),
}


def signed(word, width):
    sign = 1 << (width - 1)
    return (word & (sign - 1)) - (word & sign)


def order_references(arch, code, text, target):
    """Recover the second argument of the direct call or tail branch to check_mod_256."""
    if arch == "x86_64":
        # lea rdx, [rip+disp32] followed by call or jmp rel32
        p = code.find(b"\x48\x8d\x15")
        while p >= 0 and p + 12 <= len(code):
            disp, op, jump = struct.unpack_from("<iBi", code, p + 3)
            if op in (0xE8, 0xE9) and text + p + 12 + jump == target:
                yield text + p + 7 + disp
            p = code.find(b"\x48\x8d\x15", p + 1)
    else:
        # adrp xN, page; add x1,xN,#offset; b[l] target
        for p in range(8, len(code) - 3, 4):
            branch, = struct.unpack_from("<I", code, p)
            if branch & 0x7C000000 != 0x14000000 or text + p + 4 * signed(branch, 26) != target:
                continue
            page, add = struct.unpack_from("<II", code, p - 8)
            if (page & 0x9F000000 == 0x90000000 and add & 0xFFC0001F == 0x91000001
                    and (page & 31) == ((add >> 5) & 31) != 31):
                delta = signed(((page >> 5) & 0x7FFFF) << 2 | ((page >> 29) & 3), 21)
                yield ((text + p - 8) & ~4095) + (delta << 12) + ((add >> 10) & 4095)


def check_predicate(arch, text, code, data, constants):
    body = CODE[arch]
    require(code.count(body) == 1, "missing or ambiguous blst scalar check")
    target = text + code.index(body)
    order = ORDER.to_bytes(32, "little")
    for address in order_references(arch, code, text, target):
        offset = address - data
        if 0 <= offset <= len(constants) - 32 and constants[offset:offset + 32] == order:
            return target, address
    raise ValueError("no caller passes the BLS12-381 order to the scalar predicate")


def check_release(arch, image):
    """Read only the code and constants needed after Kamotsu's full PE checks."""
    nt, = unpack("I", image, 60)
    machine, count = unpack("HH", image, nt + 4)
    opt, = unpack("H", image, nt + 20)
    require(machine == MACHINES[arch] and image[nt:nt + 4] == b"PE\0\0", "unexpected crypto image")
    sections = {}
    for i in range(count):
        label, size, rva, raw, offset, flags = unpack("8sIIII12xI", image, nt + 24 + opt + i * 40)
        name = label.rstrip(b"\0")
        if name in (b".text", b".rdata"):
            expected = 0x60000020 if name == b".text" else 0x40000040
            require(flags == expected and 0 < size <= raw and name not in sections, "bad crypto section")
            sections[name] = (rva, span(image, offset, size))
    require(len(sections) == 2, "missing crypto section")
    return check_predicate(arch, *sections[b".text"], *sections[b".rdata"])
