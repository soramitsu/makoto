"""Read the bounded ARM64 caller, allocator and retry exercise as data.

The two generator ranges have byte pins only. Their arithmetic is
outside the control interpreter. Panic, unwinding and ABI behavior
are external contracts. All addresses are before applying a slide.
"""
from hashlib import sha256
from pathlib import Path
import struct

if __package__:
    from . import boundary_retry, boundary_storage as storage, capture_code as code
else:
    import boundary_retry
    import boundary_storage as storage
    import capture_code as code

driver, arm, require = code.driver, code.driver.arm, code.require
_add, _pair, _mem = code._add, code._pair, code._memory
_mov, _imm = storage._mov, storage._imm
BASE = 0x100000cb8
SUFFIX = "6corpus7boundedKb1_EB4_"
ADAPTER = 0x10000755c
BATCH = 0x100039618
EQ, NE, HS, LO = range(0x54000000, 0x54000004)
SETUP = "26aaefc8c68bf436102103f1c417c3da4739b3d3662b0410fb0c4eee99a89d08"
PRODUCE = "9b17388ce6531fe135a702a6b72b4d9cd03c791fdae61526658184309c63d9d9"


def _packed(words):
    return struct.pack(f"<{len(words)}I", *words)


def _bounded(words):
    r = code._Reader(BASE, words)

    def pin(end, digest):
        require(sha256(_packed(words[r.i:end])).hexdigest() == digest, "generator changed")
        r.i = end

    def store(reg, offset, size=8):
        return _mem(reg, 31, offset, load=False, size=size)

    def clear(i):
        return store(31, 240 + 24*i)

    def cmp(a, b):
        return 0xeb00001f | b << 16 | a << 5

    def stur(q, base, off):
        return 0x3c800000 | off << 12 | base << 5 | q

    r.need(0xa9ba6ffc)
    for i, pair in enumerate(code.SAVES[1:], 1):
        r.need(_pair(*pair, 31, 16*i))
    r.need(_add(29, 31, 80), 0xd10a83ff, _mov(25, 1), _mov(21, 0), _mov(20, 8),
           0x6f00e400, _pair(0, 0, 31, 192, vector=True), _add(19, 31, 224),
           _pair(0, 0, 31, 160, vector=True), _pair(0, 0, 31, 128, vector=True))
    r.need(_imm(8, 65535), cmp(1, 8), 0x9a883021, _add(0, 31, 416))
    r.jump(0x100007258)
    r.need(_mem(8, 31, 416), storage._ldur(0, 19, 200, 16), 0xb100051f)
    r.edge(270, EQ)
    # Copy the eight 24-byte headers from SP+416 to SP+224. The first
    # capacity and its pointer/length pair are already in X8 and Q0.
    r.need(_add(9, 31, 416))
    for off in (136, 152, 168):
        r.need(storage._ldur(1, 9, off, 16), stur(1, 19, off))
    r.need(_mem(10, 31, 600), store(10, 408))
    for off in (72, 88, 104, 120, 24, 40, 56):
        r.need(storage._ldur(1, 9, off, 16), stur(1, 31, 248) if off == 24 else stur(1, 19, off))
    r.need(store(8, 224), stur(0, 31, 232))
    r.edge(210, 0xb4000019)
    r.need(store(20, 8), 0xd2800017)
    pin(82, SETUP)
    r.need(store(25, 16), 0xcb170328, _imm(9, 65535), cmp(8, 9), clear(0), clear(1),
           0x9a89311c, clear(2), clear(3), clear(4), clear(5), 0x8b170389, 0x8b170388,
           store(8, 24), cmp(23, 9), clear(6), clear(7))
    r.edge(193, HS)
    r.need(_mov(25, 28))
    pin(185, PRODUCE)
    r.need(_add(0, 31, 224), _add(1, 31, 416))
    r.jump(0x10000701c)
    r.need(0xf1000739)
    r.edge(101, NE)
    r.need(_mem(3, 31, 240), _mem(25, 31, 16))
    r.edge(194)
    r.need(0xd2800003, _add(0, 31, 128), _add(1, 31, 224), 0xd2800002)
    r.jump(ADAPTER)
    r.need(0xf81703a0, 0x72001c3f)
    r.edge(213, NE)
    r.need(store(28, 416), cmp(0, 28))
    r.edge(248, NE)
    r.need(_mem(28, 31, 24), _mov(23, 28), cmp(28, 25))
    r.edge(83, LO)
    r.need(_imm(19, 0))
    r.edge(217)
    r.need(_imm(19, 0), 0xd280001c)
    r.edge(218)
    r.need(cmp(0, 28))
    r.edge(259, HS)
    r.need(_mov(19, 1), 0x8b17001c, _mem(20, 31, 8), _add(0, 31, 224))
    r.jump(0x10000180c)
    r.need(store(28, 224), store(19, 232, 1), store(25, 416), store(31, 424, 1), 0x72001e7f)
    r.edge(254, NE)
    r.need(cmp(28, 25))
    r.edge(254, NE)

    regs, fields = {}, [None]*12
    for i, (a, b) in enumerate(((8, 9), (10, 11), (12, 13), (14, 15), (17, 16), (1, 0))):
        r.need(_pair(a, b, 31, 128 + 16*i, load=True))
        regs[a], regs[b] = arm.FIELDS[2*i:2*i+2]
    for i, a, b in ((0,10,9), (2,12,11), (4,14,13), (8,8,15), (6,16,17), (10,0,1)):
        r.need(_pair(a, b, 20, i*8))
        fields[i:i+2] = regs[a], regs[b]
    require(fields == driver.RESULT, "wrong return tuple")
    r.need(_add(31, 31, 672))
    for i in range(5, 0, -1):
        r.need(_pair(*code.SAVES[i], 31, 16*i, load=True))
    r.need(0xa8c66ffc, 0xd65f03c0)

    # Distinguish the local success-count assertion, final tuple
    # assertion, out-of-range refusal and reservation error.
    r.need(0xf0000262, 0x91054042, 0xd10243a0, _add(1, 31, 416))
    r.jump(0x10003a214)
    r.edge(269)
    r.need(0xf0000262, 0x91012042, _add(0, 31, 224), _add(1, 31, 416))
    r.jump(0x100039c30)
    r.need(0xd00001e0, 0x91160800, 0xf0000262, 0x9105a042, _imm(1, 36))
    r.jump(0x10003a304)
    r.edge(269)
    r.need(0xf0000260, 0x910ae000)
    r.jump(0x10003a478)
    r.need(0xd4200020, store(0, 416, 16), 0xf00001e0, 0x9137b800, 0xf0000263,
           0x910b4063, 0xf0000264, 0x9100c084, _add(2, 31, 416), _imm(1, 43))
    r.jump(0x10003a384)
    for _ in range(2):
        r.need(_mov(19, 0), _add(0, 31, 224))
        r.jump(0x10000180c)
        r.need(_mov(0, 19))
        r.jump(0x10003e3f0)
    r.done()
    return fields


def sections(image):
    return [[s.segment, s.name, s.addr, s.size,
             sha256(image.data[s.offset:s.offset+s.size]).hexdigest()]
            for s in image.sections if s.backed and s.size]


def read(program: Path, run: Path):
    require(program.is_file() and not program.is_symlink(), "missing caller")
    image = arm.Image(program)
    previous = arm.Image(run / "measure")
    start, caller = code._code(image, SUFFIX)
    addr, adapter = code._code(image, "ffi12record_batch")
    target, kernel = code._code(image, arm.SYMBOL)
    require((start, addr, target) == (BASE, ADAPTER, BATCH), "wrong projection addresses")
    require((len(caller), len(adapter), len(kernel)) == (290, 77, 354), "wrong function sizes")
    _, old = code._code(previous, "ffi12record_batch")
    old[71] = 0x94000000 | ((target - addr - 4*71)//4)
    require(adapter == old, "different adapter beyond relocation")
    require(arm.linked(run / "measure") == _packed(kernel) and arm.frame_bytes(program) == 144,
            "changed Makoto batch")
    fields = _bounded(caller)
    require(len(sections(image)) == 14, "wrong file-backed section count")
    return {"caller": caller, "kernel": kernel, "adapter": adapter}, {
        "entry": start, "frame_bytes": 768, "tuple": fields, "generator_pins": [SETUP, PRODUCE],
        "sections": sections(image), "caller_rejected_bits": code._changes(caller, _bounded),
        "storage": storage.check(image), "retry": boundary_retry.check(image)}
