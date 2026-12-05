"""Lift optimized array loops on the source's three admitted layouts."""

from arrays import STRIDES, fixed, run
from macho import require


def write_paths(r):
    # X9=9,2,1 for Fixed,Compact,Dense. Reject at>len or count>(len-at)/stride
    # before touching the output. Empty input returns (Some,at) with no spill.
    fixed(r, 0, """f9400408 7100045f 52800029 9a891529 7100005f 5280012a 9a890149 eb01010e
                   540000a3 f940046a 9ac909cb eb0b015f 54000089 d2800000 d2800001 d65f03c0""")
    fixed(r, 0x40, """b400040a a9be57f6 a9014ff4 f940000b f940006c d100052d 7100085f 54000362
                      f10005bf 540004c1 52800020 14000007""")
    # Compact. X13=stride-1; X14=len-cursor. Every non-final record has
    # X13<X14 and cursor<len. The two CCMPs therefore select NZCV=0 and
    # the direct address. Store the header, then load one input and store it
    # at cursor+stride-1. Advance cursor and decrement both room and count.
    fixed(r, 0x70, """8b090021 38401590 382f6970 cb0901ce f100054a 54000ea0 eb0e01bf
                      fa489022 fa488020 aa0103ef 54000063""")
    fixed(r, 0xa4, "382f6960 8b0101af eb0801ff 54fffe03")
    # Dense. The end test and input post-increment cover exactly the count.
    # X13=0 and the only output location is cursor+X13.
    fixed(r, 0xc0, """52800020 d65f03c0 52800020 14000006 8b090021 3840158f 382e696f
                      f100054a 54000bc0 8b0101ae eb0801df 54ffff23""")
    # Fixed. X14 is the input index, X15=stride-2=7, X13=stride-1=8.
    # The slice guard implies each room check; 7<8 excludes vector zero
    # stores. The only live zero-fill path is the short byte loop at +228.
    fixed(r, 0xfc, """d280000e d100092f 927ae5f0 b2400211 927d09e2 927df1e3 b2400064 8b0b0020
                      91008405 91000566 cb0303e7 91000433 6f00e400 52800020 14000009
                      8b090021 386e6995 38346975 910005ce 8b0900a5 8b090273 eb0a01df 54000820
                      eb010114 54000103 eb1401bf 540000c8 38216960 f10021ff 540002c2
                      52800035 1400002c""")
    fixed(r, 0x228, """cb1501b4 8b150175 38216abf 910006b5 f1000694 54ffffa1
                       8b0d0034 eb08029f 54fff783""")
    fixed(r, 0x258, "a9414ff4 a8c257f6 d65f03c0")
    plans = []
    for stride in STRIDES:
        cells = {stride-1: None}  # native store of source byte i
        if stride > 1:
            cells[0] = r.get(0x68 if stride == 2 else 0x130) >> 5 & 65535
        if stride == 9:
            start = r.get(0x174) >> 5 & 65535
            require(0 < start < stride-1, "wrong zero-fill seed")
            pos, left = start, stride-1-start
            while left:
                require(0 <= pos < stride and pos not in cells, "invalid zero-fill store")
                cells[pos] = 0
                pos += r.get(0x234) >> 10 & 4095
                step = r.get(0x238) >> 10 & 4095
                require(0 < step <= left, "invalid zero-fill progress")
                left -= step
        require(sorted(cells) == list(range(stride)), "incomplete array writer")
        plans.append([cells[j] for j in range(stride)])
    return plans


def read_paths(r):
    # X10=stride; reject at>end, end>len and count>(end-at)/stride. All
    # guards precede header reads and output writes; MADD below cannot wrap.
    fixed(r, 0, """aa0003e9 d2800000 7100047f 5280002a 9a8a154a 7100007f 5280012b 9a8a016a
                   eb01004d 540001a3 aa0103e8 f940052b aa0003e1 eb0b005f 54000768 f940048c
                   9aca09ad eb0d019f 540000c9 d2800000 d2800001 d65f03c0 aa0003e1 d65f03c0""")
    fixed(r, 0x60, """f9400129 f940008d 9b0a2181 7100047f 540003a8 eb01011f 54000362 f100057f
                      9a9f856e f100055f 54fffe20 aa0803ef d2800010 aa0a03f1 14000007""")
    # X15 is the record cursor. x0=(cursor+j)-2; 2 ≤ j ≤ stride and the
    # whole record is in bounds, so only the direct address reaches LDRB.
    fixed(r, 0x9c, """d378de10 38606920 aa000210 d1000631 f100063f 54000100
                      8b1101e0 d1000800 eb0b001f 54fffee3""")
    # Compare assembled LE header to 1 and advance, or return the zero
    # option before extracting anything. Dense skips header validation.
    fixed(r, 0xd0, """f100061f 54fffbc1 8b0a01ef eb0101ff 54fffd83 b400022c 8b080148
                      d1000508 52800020 14000006""")
    # X8 starts at at+stride-1. Each input load is bounded by iteration;
    # the post-incremented output pointer takes exactly count byte stores.
    fixed(r, 0xf8, """386e692e 380015ae 8b0a0108 f100058c 540000e0 aa0803ee eb0b011f 54ffff23""")
    fixed(r, 0x124, "d65f03c0 52800020 d65f03c0")
    checks = []
    for stride in STRIDES:
        lanes = [None] * 8
        j = stride
        while j > 1:
            byte_index = j - (r.get(0xb8) >> 10 & 4095)
            require(0 <= byte_index < stride-1, "read outside array header")
            shift_bits = (64 - (r.get(0x9c) >> 16 & 63)) % 64
            require(shift_bits == 8, "incorrect header lane shift")
            lanes = [byte_index] + lanes[:7]
            decrement = r.get(0xa8) >> 10 & 4095
            require(0 < decrement < j, "invalid header loop decrement")
            j -= decrement
        require(lanes == list(range(stride-1)) + [None]*(9-stride), "wrong decoded header")
        checks.append(lanes[:stride-1])
    return checks


def check(image, core, out):
    """The two array leaves are inlined. Check the encoder's direct call to that writer."""
    return run(image, core, out, write_paths, read_paths)
