"""Compare induction schedules and generated counterexamples.

Time the CLI through publication or rejection. Separately compile each distinct
published source and compare all byte pairs or a targeted wide-input panel.
For --wide, adaptive+values gets all eight scalar IDs from its width's four
teachers mixed with 56 distractors in sorted order. adaptive+unrelated keeps
the distractors and replaces all eight IDs. Neither list supplies pairings.
For --multiple, compare 32 teachers with three or four isolated exceptions.
On wide inputs adaptive+feedback uses a stronger teacher that returns
runtime comparison orderings alongside labels. It gets no vocabulary or Core.
Add --bit to compare a teacher returning just the parity of less-than
orderings among the first 32 executed integer equality and inequality tests.
Use --parity-case to repeat the one miss from the 512-teacher comparison.
With this suite, --previous expects a compiler that missed all four pairs.
Use --cancellations to compare the 13 paired misses and one held-out miss.
For this suite, --previous expects the parity search with one midpoint retry.
Use --close-pairs for the two later misses and --two for 64 teachers with
two isolated exceptions. Both compare against build 40e3dc12 with --previous.
Use --tight for the two 32-bit misses from the next stress test and
--random-two for 256 teachers with two independently placed exceptions.
Both compare against build 84bde429 with --previous.
Use --three for the two paired misses and one shared-guard miss from
build 1ceebfc9. Use --new-three for the next three misses from build
0a28d13c. Use --holdout-three for the three misses on the unseen teachers
from build 02decfe1. Use --shared-case for the 64-bit shared guard at seed
38125 missed by build 42800e84. Use --guard-three for the paired, mixed and
shared misses at seeds 40055, 41008 and 44085 from build e834f261.
Use --trio-six for the six four-exception misses from build 574f1db6.
Use --six-three for the three --six-holdout misses from build db2ac048.
Use --next-seven for the seven --next-holdout and --next-validation
misses from build f899bc6d.
Use --seven-eight for the eight --seven-holdout and --seven-validation
misses from build 76e4b7ee.
Use --eight-one for the 32-bit shared guard at seed 65042 missed on
--eight-holdout by build b66fd234.
Use --nine-six for the six --nine-holdout and --nine-validation
misses from build aa546156.
Use --ten-eight for the eight --ten-holdout and --ten-validation
misses from build b69e8a33.
Use --eleven-five and --twelve-five for the five misses each from
--eleven-holdout and --twelve-holdout in build b84408d7.
Use --thirteen-three for the three misses from --thirteen-holdout and
--thirteen-validation in build e7979053.
Use --fourteen-five for the five misses from --fourteen-holdout and
--fourteen-validation in build dab38c77.
Use --fifteen-two for the two misses from --fifteen-holdout and
--fifteen-validation in build e2031a00.
Use --sixteen-five for the five misses from --sixteen-holdout and
--sixteen-validation in build 583ac54c.
Use --seventeen-five for the five misses from --seventeen-holdout and
--seventeen-validation in build ecfebf23.
Use --eighteen-eleven for the eleven misses from --eighteen-holdout and
--eighteen-validation in build 8081edca.
Use --nineteen-three for the three misses from --nineteen-holdout in build 14fb2769.
Use --twenty-three for the three misses from --twenty-holdout and
--twenty-validation in build 40f83d47.
Use --twenty-one-six for the six misses from --twenty-one-holdout and
--twenty-one-validation in build a4e4f17a.
With --wide or --opaque, --bit and --previous together include the earlier
compiler's parity search as well.
"""

import argparse
import hashlib
import json
import platform
import shutil
import struct
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

import induction_ranking as bench


GUARDED = ("if y == 0 { 0u8 } else { (x / y) ^ (x % y) }",
           lambda x, y: (x // y) ^ (x % y) if y else 0)
# These teachers have effects outside the original 128 observations and
# interventions. Every contract still constrains only the origin.
EXCEPTIONS = {
    "rare": ("if x == 137 && y == 91 { x +% y } else { x ^ y }",
             lambda x, y: (x + y) & 255 if (x, y) == (137, 91) else x ^ y),
    "dormant": ("if x == 53 && y == 87 { 1u8 } else { 0u8 }",
                lambda x, y: int((x, y) == (53, 87))),
    "inactive": ("if x == 129 && y == 39 { 0u8 } else { x }",
                 lambda x, y: 0 if (x, y) == (129, 39) else x),
    "boundary": ("if x == 1 && y == 1 { 1u8 } else { 0u8 }",
                 lambda x, y: int((x, y) == (1, 1))),
    "refit": ("if x == 1 { 0u8 } else { x ^ y }",
              lambda x, y: 0 if x == 1 else x ^ y),
}
RANKINGS = ("size", "learned", "adaptive")
CONTROLS = ("discover", "memory", "representation", "bit-tree")
VALUE_MODES = ("adaptive+values", "adaptive+unrelated")
WIDE_OPAQUE = ("adaptive+opaque", "adaptive+opaque2x", *VALUE_MODES)
FEEDBACK = "adaptive+feedback"
BIT = "adaptive+bit"
FEEDBACK_COUNTS = ("feedback_queries", "feedback_found")
OPAQUE_COUNTS = ("opaque_queries", "opaque_found", "range_guards", "shift_guards")


def query_limit(mode):
    return 131072 if mode == "adaptive+opaque2x" else 65536


def words(state):
    # Reproduce the independent streams from the Rust counterexamples example.
    mask = (1 << 64) - 1
    while True:
        state ^= (state << 13) & mask
        state ^= state >> 7
        state ^= (state << 17) & mask
        yield state


def wide_panel(mask):
    values = words(0x123456789ABCDEF0)
    panel = [(137, 91), (0, 0), (mask, mask)]
    for _ in range(1024):
        x, y = next(values) & mask, next(values) & mask
        panel.extend(((x, y), (x, x), (x, 1), (mask, y), (x, (x + 1) & mask)))
    return panel


def isolated_pair(name, width, a, b, panel):
    expr = (f"if x == {a}u{width} && y == {b}u{width} "
            f"{{ (x ^ y) ^ 1u{width} }} else {{ x ^ y }}")

    def oracle(x, y):
        return x ^ y ^ int((x, y) == (a, b))

    return f"u{width}_{name}", width, expr, oracle, panel


def wide_ids():
    points = words(0x9E3779B97F4A7C15)
    for width in (32, 64):
        mask = (1 << width) - 1
        ids = []
        for seed in (73, 937, 5197, 8279):
            # The Rust suite also draws a small pair before each wide pair.
            next(points)
            next(points)
            ids.append((seed, next(points) & mask, next(points) & mask))
        yield width, ids


def wide_cases():
    for width, ids in wide_ids():
        panel = wide_panel((1 << width) - 1)
        for seed, a, b in ids:
            yield isolated_pair(seed, width, a, b, [*panel, (a, b)])


def multiple_cases(parity_case=False, *, held=False):
    """Reproduce the Rust panel, scoring with an independent point lookup."""
    streams = {
        "multi_wide": words(0x0D95748F728EB658),
        "shared": words(0x718BCD5882154AEE),
        "mixed": words(0x2FFD72DBD01ADFB7),
        "multi_tail": words(0xB8E1AFED6A267E96),
    }
    widths, seeds, selected = (32, 64), (73, 937, 5197, 8279), None
    if parity_case:
        # Advance the independent stream through all earlier draws, including
        # coordinate rejections, exactly as in the 512-teacher Rust suite.
        streams = {"multi_wide": words(0xD1310BA698DFB5AC)}
        widths, seeds, selected = (32,), range(2001, 2050), (32, 2049)
    elif held:
        # The held-out stream continues from the 32-bit teachers into the 64-bit ones.
        streams = {"multi_wide": words(0x3C6EF372FE94F82B)}
        seeds, selected = range(3001, 3129), (64, 3072)
    yield from multiple_streams(streams, widths, seeds, selected)


def multiple_streams(streams, widths, seeds, selected):
    for width in widths:
        mask = (1 << width) - 1
        base = wide_panel(mask)
        for seed in seeds:
            for family, draws in streams.items():
                used = []

                def coordinate():
                    for _ in range(1024):
                        value = next(draws)
                        if family == "multi_tail":
                            value = mask - 2 - value % 63
                        else:
                            value &= mask
                            if value <= 3 or value >= mask - 3:
                                continue
                        if all(abs(value - prev) > 2 for prev in used):
                            used.append(value)
                            return value
                    raise ValueError("unable to separate exception coordinates")

                if family == "shared":
                    x = coordinate()
                    points = [(x, coordinate()) for _ in range(3)]
                elif family == "mixed":
                    points = [(1, mask - 1), *((coordinate(), coordinate()) for _ in range(2))]
                else:
                    pairs = 4 if family == "multi_wide" else 3
                    points = [(coordinate(), coordinate()) for _ in range(pairs)]
                if selected is not None and (width, seed) != selected:
                    continue
                yield multiple_teacher(width, family, seed, points, base)


def paired_cases(state, seeds, selected=None, *, two=False, binned=True):
    """Advance one stream across both widths, selecting cases only after each draw."""
    draws = words(state)
    family = "multi_two" if two else "multi_wide"
    for width in (32, 64):
        mask = (1 << width) - 1
        base = wide_panel(mask)
        span = 1 << (width - 7)
        for seed in seeds:
            a = b = 1 + next(draws) % 126
            while b == a:
                b = 1 + next(draws) % 126
            bins = (a, b) if two else (a, a, b, b)
            # Even the unstratified suite drew both bins before ignoring
            # their positions and using the full word for each coordinate.
            if binned:
                points = [(i * span + (next(draws) & (span - 1)), next(draws) & mask) for i in bins]
            else:
                points = [(next(draws) & mask, next(draws) & mask) for _ in bins]
            if selected is not None and seed not in selected.get(width, ()):
                continue
            # The paired suite alternates the first tested axis.
            y_first = seed % 2 == 1
            if y_first:
                points = [(y, x) for x, y in points]
            yield multiple_teacher(width, family, seed, points, base, y_first)


def cancellation_cases():
    failures = {
        32: {5009, 5017, 5021, 5027},
        64: {5003, 5007, 5010, 5021, 5022, 5024, 5026, 5027, 5028},
    }
    yield from paired_cases(0x6A09E667F3BCC909, range(5001, 5033), failures)
    yield from multiple_cases(held=True)


def close_pair_cases():
    yield from paired_cases(0xE613728B496CAC77, range(6001, 6065), {64: {6005, 6025}})


def two_cases():
    yield from paired_cases(0xB12EC35DF019B744, range(8001, 8033), two=True)


def tight_cases():
    yield from paired_cases(0xBC82F7C93521316A, range(10001, 10065), {32: {10028, 10031}})


def random_two_cases():
    yield from paired_cases(0x745C00FC5D72D259, range(9001, 9129), two=True, binned=False)


def three_cases():
    yield from paired_cases(0x5B18365B4790A5A8, range(13001, 13065), {32: {13033}})
    yield from multiple_streams({"shared": words(0xB81243F0FD218F0D)}, (32,), range(14001, 14053), (32, 14052))
    yield from paired_cases(0x42914EABD3007131, range(16001, 16065), {32: {16059}})


def new_three_cases():
    yield from paired_cases(0x8A870FFA64BA318E, range(19001, 19065), {32: {19022}})
    yield from multiple_streams({"shared": words(0x4E58895545A433EE)}, (32,), range(20001, 20058), (32, 20057))
    yield from paired_cases(0xE461BC39FA735DF4, range(22001, 22065), {32: {22012}})


def holdout_three_cases():
    yield from paired_cases(0x53AA954FEB4473B9, range(28001, 28065), {64: {28011, 28049}})
    yield from multiple_streams({"multi_wide": words(0xE1C3765FC8854AD2)}, (32,), range(29001, 29087), (32, 29086))


def shared_case():
    # The reserve stream draws all 128 u32 teachers before the u64 teachers.
    yield from multiple_streams({"shared": words(0xD90256A1C40D3E87)}, (32, 64), range(38001, 38129), (64, 38125))


def guard_three_cases():
    # The paired and mixed teachers come from --guard-holdout, the shared one from --guard-test.
    yield from paired_cases(0x96CFE3DB7CA0D29C, range(40001, 40065), {32: {40055}})
    yield from multiple_streams({"mixed": words(0xB9FCE94EB35CFCAE)}, (32,), range(41001, 41009), (32, 41008))
    yield from multiple_streams({"shared": words(0x22DA52B9A2BEF38E)}, (32,), range(44001, 44086), (32, 44085))


def trio_six_cases():
    # Both --trio-holdout streams advance through all u32 draws before u64.
    paired = {32: {46022}, 64: {46009, 46014, 46029, 46050}}
    yield from paired_cases(0x17A346CEFC7041E9, range(46001, 46065), paired)
    yield from multiple_streams({"multi_wide": words(0x18A22EA2D18604A4)}, (32, 64), range(47001, 47129), (64, 47108))


def six_three_cases():
    # Replay the independent two-guard, paired and shared streams in order.
    yield from paired_cases(0x6C232B2DB9779173, range(48001, 48129), {32: {48075}}, two=True, binned=False)
    yield from paired_cases(0x45BBF9EDE022012C, range(49001, 49065), {32: {49028}})
    yield from multiple_streams({"shared": words(0x6373C225E449AA09)}, (32, 64), range(50001, 50129), (64, 50018))


def next_seven_cases():
    # Each batch has independent paired and unstratified four-guard streams.
    yield from paired_cases(0xFAAC927AEF3415E8, range(52001, 52065), {32: {52010}, 64: {52055}})
    yield from multiple_streams({"multi_wide": words(0xF7546BC45FE59FB6)}, (32,), range(53001, 53101), (32, 53100))
    yield from paired_cases(0xCF19A957D6D1F3A0, range(55001, 55065), {32: {55063}, 64: {55044}})
    for seed in (56057, 56060):
        yield from multiple_streams({"multi_wide": words(0xACC602CA26D307E9)}, (32,), range(56001, seed + 1), (32, seed))


def seven_eight_cases():
    # The 64-bit streams continue from the end of all 32-bit draws.
    yield from paired_cases(0x9044335556DF4AF2, range(58001, 58065), {32: {58026}, 64: {58017, 58037, 58042}})
    for seed in (59008, 59114):
        yield from multiple_streams({"shared": words(0xBA1B00C12850DBB9)}, (32,), range(59001, seed + 1), (32, seed))
    yield from paired_cases(0x94366D938A6EDE88, range(61001, 61065), {64: {61014}})
    yield from multiple_streams({"multi_wide": words(0xAE42E3854904E222)}, (32, 64), range(62001, 62129), (64, 62064))


def eight_one_cases():
    yield from multiple_streams({"shared": words(0x48E5C2912193DEA8)}, (32,), range(65001, 65043), (32, 65042))


def nine_six_cases():
    # The paired stream advances through all u32 draws before u64.
    yield from paired_cases(0xDA759E1F4BFDF08E, range(70001, 70065), {64: {70044, 70049, 70060, 70063}})
    yield from multiple_streams({"multi_wide": words(0x0D24375A8EEC9237)}, (32,), range(71001, 71024), (32, 71023))
    yield from multiple_streams({"multi_wide": words(0x7F8880A49F92565A)}, (32,), range(74001, 74034), (32, 74033))


def ten_eight_cases():
    yield from paired_cases(0xC549F021E9996553, range(76001, 76065), {64: {76052}})
    yield from multiple_streams({"multi_wide": words(0xAEF8A692C4BD4F25)}, (32,), range(77001, 77117), (32, 77116))
    yield from multiple_streams({"shared": words(0x389E36F93787B5C2)}, (32, 64), range(77001, 77129), (64, 77015))
    # Each 64-bit case follows the entire 32-bit stream.
    for selected in [(32, 80033), (32, 80035), (64, 80034), (64, 80058), (64, 80087)]:
        yield from multiple_streams({"shared": words(0x5A6D95313707F75C)}, (32, 64), range(80001, 80129), selected)


def eleven_five_cases():
    # Each stream draws all 128 32-bit teachers before the 64-bit ones.
    streams = {"multi_wide": 0xE4D0E5DC305516DB, "shared": 0x62C34D841C90EF2A}
    for family, width, seed in [
        ("multi_wide", 32, 83019), ("multi_wide", 32, 83104), ("shared", 32, 83121),
        ("shared", 64, 83021), ("multi_wide", 64, 83077),
    ]:
        yield from multiple_streams({family: words(streams[family])}, (32, 64), range(83001, 83129), (width, seed))


def twelve_five_cases():
    for selected in [(32, 89062), (32, 89128), (64, 89006), (64, 89033)]:
        yield from multiple_streams({"shared": words(0xAD6A58787F7628E2)}, (32, 64), range(89001, 89129), selected)
    yield from multiple_streams({"multi_wide": words(0x90BB4DFFC70E7DDC)}, (32, 64), range(89001, 89129), (64, 89126))


def thirteen_three_cases():
    yield from multiple_streams({"shared": words(0x2DC70AE64F610E95)}, (32,), range(95001, 95084), (32, 95083))
    # The 64-bit streams continue after all 128 draws for 32-bit teachers.
    yield from multiple_streams({"multi_wide": words(0x45B28CCD10D49650)}, (32, 64), range(95001, 95129), (64, 95067))
    yield from multiple_streams({"multi_wide": words(0x3283E9FDB400FBA7)}, (32, 64), range(98001, 98129), (64, 98127))


def fourteen_five_cases():
    yield from multiple_streams({"shared": words(0x0454FE7F046C7AB8)}, (32,), range(101001, 101026), (32, 101025))
    yield from multiple_streams({"multi_wide": words(0xA7B9370528AF206B)}, (32,), range(101001, 101059), (32, 101058))
    # Advance the independent two-point stream across all u32 teachers before u64.
    yield from paired_cases(0xDEC8870E53768D14, range(102001, 102129), {64: {102028}}, two=True, binned=False)
    yield from paired_cases(0x440E6FD9A7F2D3EA, range(103001, 103065), {32: {103030}})
    yield from multiple_streams({"multi_wide": words(0xEE0AAB4E5AB8125E)}, (32,), range(104001, 104065), (32, 104064))


def fifteen_two_cases():
    yield from paired_cases(0xF3D8EFA29FA9ACED, range(106001, 106065), {32: {106017}})
    # The 64-bit wide stream continues after the 128 draws for 32-bit teachers.
    yield from multiple_streams({"multi_wide": words(0x0DF6E5784D73413F)}, (32, 64), range(110001, 110129), (64, 110061))


def sixteen_five_cases():
    # Each family advances through the 32-bit teachers before the 64-bit ones.
    yield from paired_cases(0xEA584DF854067194, range(112001, 112065), {64: {112001}})
    yield from multiple_streams({"shared": words(0x64DB35E5D843EC92)}, (32,), range(113001, 113129), (32, 113125))
    yield from multiple_streams({"multi_wide": words(0xD5B6D3B3191EAF2D)}, (32, 64), range(113001, 113129), (64, 113015))
    yield from multiple_streams({"multi_wide": words(0xED46FEF3EEF208BD)}, (32,), range(116001, 116129), (32, 116075))
    yield from multiple_streams({"shared": words(0x9672631901FF39FF)}, (32, 64), range(116001, 116129), (64, 116115))


def seventeen_five_cases():
    # Preserve both widths of the paired streams and their alternating first axis.
    yield from paired_cases(0x3895498ABC57414F, range(118001, 118065), {32: {118063}, 64: {118029}})
    yield from multiple_streams({"shared": words(0x3F7AC074DB169C96)}, (32,), range(119001, 119129), (32, 119076))
    yield from paired_cases(0xC015FC7A6051B5E1, range(121001, 121065), {64: {121022}})
    yield from multiple_streams({"multi_wide": words(0xE200D4A793502F18)}, (32,), range(122001, 122129), (32, 122063))


def eighteen_eleven_cases():
    yield from paired_cases(0x338246BB510D341E, range(123001, 123129), {64: {123018}}, two=True, binned=False)
    yield from paired_cases(0x3B02E68994B1394B, range(124001, 124065), {32: {124042, 124062}})
    # Advance the 32-bit draws of each independent stream before selecting a 64-bit case.
    yield from multiple_streams({"shared": words(0x93A72065A02DFCC4)}, (32,), range(125001, 125129), (32, 125021))
    for case in ((32, 125051), (32, 125118), (64, 125044), (64, 125080)):
        yield from multiple_streams({"multi_wide": words(0xC9ADF5E7ECBFFF84)}, (32, 64), range(125001, 125129), case)
    for case in ((32, 128032), (64, 128047), (64, 128076)):
        yield from multiple_streams({"shared": words(0xE457A1F5D9EFF68C)}, (32, 64), range(128001, 128129), case)


def nineteen_three_cases():
    yield from paired_cases(0xB8987F16D3D6A912, range(130001, 130065), {64: {130023}})
    for case in ((32, 131024), (64, 131079)):
        yield from multiple_streams({"multi_wide": words(0x815078C6A2D73D91)}, (32, 64), range(131001, 131129), case)


def twenty_three_cases():
    yield from paired_cases(0xFA3442E04F3ECDBE, range(136001, 136065), {32: {136041}})
    yield from multiple_streams({"multi_wide": words(0x35C7D74B533882ED)}, (32,), range(137001, 137129), (32, 137001))
    yield from multiple_streams({"shared": words(0x7589F8DD82F2B305)}, (32, 64), range(140001, 140129), (64, 140042))


def twenty_one_six_cases():
    yield from paired_cases(0xCD9B48B8D23875BB, range(142001, 142065), {64: {142026}})
    for seed in (143008, 143068, 143114):
        yield from multiple_streams({"multi_wide": words(0xED7513D1B834E504)}, (32, 64), range(143001, 143129), (64, seed))
    yield from paired_cases(0x9A61BDC60DD9B048, range(145001, 145065), {64: {145016}})
    yield from multiple_streams({"multi_wide": words(0x798BAD7EB5CA1924)}, (32, 64), range(146001, 146129), (64, 146003))


def multiple_teacher(width, family, seed, points, base, y_first=False):
    changes = {pair: 1 << i for i, pair in enumerate(points)}

    def oracle(x, y):
        return x ^ y ^ changes.get((x, y), 0)

    panel = base.copy()
    expr = "x ^ y"
    for (x, y), flip in reversed(changes.items()):
        panel.extend((a, b) for a in range(x - 1, x + 2) for b in range(y - 1, y + 2))
        panel.append((y, x))
        panel.extend((a if a != x else b, y) for a, b in points if (a, b) != (x, y))
        guard = f"y == {y}u{width}"
        if family != "shared":
            x_test = f"x == {x}u{width}"
            guard = f"{guard} && {x_test}" if y_first else f"{x_test} && {guard}"
        expr = f"if {guard} {{ (x ^ y) ^ {flip}u{width} }} else {{ {expr} }}"
    if family == "shared":
        expr = f"if x == {points[0][0]}u{width} {{ {expr} }} else {{ x ^ y }}"
    return f"u{width}_{family}_{seed}", width, expr, oracle, panel


def wide_vocabularies(root):
    # A synthetic domain vocabulary shared by all four teachers of a width.
    # Include all eight IDs before fitting, without pairings, field names,
    # labels, source inspection or access to the scoring panels. Replace just
    # those eight entries with unrelated IDs for the negative control.
    flags = [*bench.FLAGS["adaptive"], "--counterexamples", "opaque"]
    bench.FLAGS["adaptive+opaque"] = flags
    bench.FLAGS["adaptive+opaque2x"] = [*flags, "--probe-limit", str(query_limit("adaptive+opaque2x"))]
    digests = {}
    for width, ids in wide_ids():
        pool = [x for _, a, b in ids for x in (a, b)]
        if len(set(pool)) != 8 or 0 in pool:
            raise ValueError(f"expected eight distinct nonzero IDs for u{width}")
        noise = words(0x243F6A8885A308D3 ^ width)
        distractors = []
        while len(distractors) < 64:
            x = next(noise) & ((1 << width) - 1)
            if x and x not in pool and x not in distractors:
                distractors.append(x)
        for mode, entries in zip(VALUE_MODES, (pool + distractors[:56], distractors)):
            values = sorted(entries)
            # Width-specific flag keys avoid mutating the shared command
            # table while u32 and u64 jobs run concurrently.
            key = f"{mode}-u{width}"
            path = root / f"{key}.json"
            path.write_text(json.dumps(values) + "\n")
            bench.FLAGS[key] = [*flags, "--probe-values", path]
            digests[key] = "sha256:" + hashlib.sha256(struct.pack("<64Q", *values)).hexdigest()
    return digests


def check_wide_probes(record, checks, mode, digest):
    if mode == "previous+bit":
        mode = BIT
    raised = mode == "adaptive+opaque2x"
    if (("query_limit" in checks) != raised or checks.get("query_limit", 65536) != query_limit(mode)
            or (raised and record["queries"] <= 65536)
            or checks["checked"] != bench.PANELS["training"] + record["queries"]):
        raise ValueError(f"unexpected query coverage for {mode}")
    hit = int(mode in ("adaptive+values", FEEDBACK, BIT))
    if checks["found"] != hit or checks["corrections"] != hit or checks["opaque_found"]:
        raise ValueError(f"unexpected counterexample attribution for {mode}")
    if mode in VALUE_MODES:
        # The 64 x 64 product, plus the eight neighbors of an isolated hit.
        if (checks["probe_values"] != 64 or checks["probe_values_digest"] != digest
                or checks["value_queries"] != 4096 + 8 * hit or checks["value_found"] != hit):
            raise ValueError(f"unexpected probe vocabulary or coverage for {mode}")
        for key in ("value_queries", "value_found"):
            record[key] = checks[key]
    if mode in (FEEDBACK, BIT) and checks["feedback_found"] != 1:
        raise ValueError("missing comparison-guided counterexample")
    if not hit and not checks["opaque_queries"]:
        raise ValueError(f"missing opaque probes for {mode}")
    record["checked"] = checks["checked"]


def opaque_cases():
    # Each effect is absent from the CLI's 128 training rows. Independently
    # check the affected inputs and their neighbors after publication.
    values = words(0x6A09E667F3BCC909)
    for width in (32, 64):
        mask = (1 << width) - 1
        panel = wide_panel(mask)
        for name, a, b in (("powers", 1 << (width - 6), 1 << (width - 11)),
                           ("near_max", mask - 17, mask - 43)):
            neighbors = [(x, y) for x in range(a - 1, a + 2) for y in range(b - 1, b + 2)]
            yield isolated_pair(name, width, a, b, panel + neighbors)

        start = 2 * mask // 5
        for name, lo, hi in (("tail", mask - 37181, mask),
                             ("band", start, start + (1 << (width - 10)) - 1)):
            guard = f"x >= {lo}u{width}"
            edges = [lo - 1, lo, hi]
            if hi < mask:
                guard += f" && x <= {hi}u{width}"
                edges.append(hi + 1)
            expr = f"if {guard} {{ 1u{width} }} else {{ 0u{width} }}"

            def oracle(x, y, lo=lo, hi=hi):
                return int(lo <= x <= hi)

            targeted = panel.copy()
            for _ in range(256):
                y = next(values) & mask
                targeted.extend((x, y) for x in edges)
                targeted.append((lo + next(values) % (hi - lo + 1), y))
            yield f"u{width}_{name}", width, expr, oracle, targeted

        expr = f"if y == (x >> 11u32) {{ y }} else {{ 0u{width} }}"
        targeted = panel.copy()
        for _ in range(512):
            x = (1 << 11) + next(values) % ((1 << width) - (1 << 11))
            y = x >> 11
            targeted.extend(((x, y), (x, y - 1), (x, y + 1)))
        yield f"u{width}_shift", width, expr, lambda x, y: y if y == x >> 11 else 0, targeted


def check_wide(args, output, expected, panel):
    source = subprocess.check_output(
        [args.makotoc, "emit-c", "--release", "--library", output],
        env=bench.ENV, stderr=subprocess.PIPE, timeout=args.timeout,
    )
    main = b"""
#include <stdio.h>
#include <stdint.h>
int main(void) {
    uint64_t pair[2];
    while (fread(pair, sizeof(pair), 1, stdin) == 1) {
        uint64_t results[2] = {
            makoto_5ranks_4pair_read(pair[0], pair[1]),
            makoto_5ranks_4pair_preview(pair[0], pair[1])
        };
        if (fwrite(results, sizeof(results), 1, stdout) != 1) return 1;
    }
    return ferror(stdin);
}
"""
    exe = output.parent / "verify"
    subprocess.run(["clang", "-std=c11", "-O3", "-x", "c", "-", "-o", exe],
                   check=True, timeout=args.timeout, input=source + main)
    inputs = b"".join(struct.pack("=QQ", *row) for row in panel)
    raw = subprocess.check_output([exe], timeout=args.timeout, input=inputs)
    if len(raw) != len(inputs):
        raise ValueError("incomplete native wide panel")
    exact = 0
    for row, (teacher, preview) in zip(panel, struct.iter_unpack("=QQ", raw)):
        if teacher != expected(*row):
            raise ValueError(f"teacher disagrees with Python at {row}")
        exact += preview == teacher
    return dict(inputs=len(panel), exact=exact)


def measure(args, root, case, offset):
    package = root / "teacher"
    width, panel = args.panels.get(case, (8, None))
    bench.fixture(package, case, width)
    modes = [*RANKINGS, *(ranking + "+auto" for ranking in RANKINGS)]
    if args.multiple:
        modes = ["adaptive", "adaptive+auto", "adaptive+guided", "adaptive+opaque", "adaptive+opaque2x"]
    elif args.opaque:
        modes.extend(ranking + "+opaque" for ranking in RANKINGS)
    elif panel:
        modes.extend(ranking + "+guided" for ranking in RANKINGS)
        modes.extend(WIDE_OPAQUE)
    if panel:
        modes.append(FEEDBACK)
        if args.bit:
            modes.append(BIT)
    if args.previous:
        previous = argparse.Namespace(**{**vars(args), "kamotsu": args.previous})
        if args.compare_bit:
            modes.append("previous+bit")
        elif args.multiple:
            modes.extend(("previous+feedback", "previous+guided", "previous+opaque"))
        else:
            modes.extend(("previous", "previous+auto"))
            if args.bit:
                modes.append("previous+bit")
    if panel or case in EXCEPTIONS:
        modes.append("adaptive+boundary")
    order = []
    for trial in range(max(args.trials, args.probe_trials)):
        shift = (offset + trial) % len(modes)
        for mode in modes[shift:] + modes[:shift]:
            if trial < (args.probe_trials if "+" in mode else args.trials):
                order.append(mode)
    if args.controls:
        modes.extend(CONTROLS)
        order.extend(CONTROLS)

    fits, times, outputs, panels = {}, {}, {}, set()
    for i, mode in enumerate(order):
        output = root / f"fit-{i}"
        tool = previous if mode.startswith("previous") else args
        key = f"{mode}-u{width}" if mode in VALUE_MODES else mode
        record, elapsed = bench.learn(tool, package, output, key)
        if "fit" in record and mode not in CONTROLS:
            fit = record["fit"]
            model = fit["model"]
            ranking, _, probes = mode.partition("+")
            if mode in WIDE_OPAQUE:
                probes = "opaque"
            if ranking == "previous":
                ranking = "adaptive"
            if model["ranking"] != ranking or bool(model["cost_table_digest"]) != (ranking != "size"):
                raise ValueError(f"wrong ranking in {case} {mode}")
            record.update(model["search"])
            if ranking == "adaptive" and record["work"] != record["size_work"] + record["learned_work"]:
                raise ValueError(f"unaccounted search work in {case} {mode}")
            if probes:
                checks = model["counterexamples"]
                if (checks["mode"] != probes or checks["queries"] > record["queries"]
                        or checks["exhaustive"] != (width == 8 and checks["checked"] == 65536)
                        or (width == 8 and probes == "auto" and not checks["exhaustive"])):
                    raise ValueError(f"unexpected counterexample coverage in {case} {mode}")
                if not args.multiple and probes == "guided" and (checks["guided_found"] != 1 or checks["corrections"] != 1
                                           or not 0 < checks["guided_queries"] <= checks["queries"]):
                    raise ValueError(f"missing guided counterexample in {case} {mode}")
                if probes in ("opaque", "feedback", "bit"):
                    value_keys = ("probe_values", "probe_values_digest", "value_queries", "value_found")
                    if mode not in VALUE_MODES and any(k in checks for k in value_keys):
                        raise ValueError(f"unexpected vocabulary for {mode}")
                    calls = checks["opaque_queries"] + checks.get("value_queries", 0) + checks.get("feedback_queries", 0)
                    if (any(checks.get(k, 0) for k in ("guidance_values", "guided_queries", "guided_found"))
                            or calls > checks["queries"]
                            or checks["opaque_found"] > checks["found"]):
                        raise ValueError(f"unexpected counterexample counts in {case} {mode}")
                    if probes in ("feedback", "bit"):
                        if checks["feedback_found"] > min(checks["feedback_queries"], checks["found"]):
                            raise ValueError(f"unexpected comparison feedback in {case} {mode}")
                        for counter in FEEDBACK_COUNTS:
                            record[counter] = checks[counter]
                    elif any(k in checks for k in FEEDBACK_COUNTS):
                        raise ValueError(f"unexpected feedback channel in {case} {mode}")
                    if probes == "bit":
                        bits = checks["feedback_bits"]
                        if (not 0 <= bits <= record["queries"] or bits != checks["feedback_queries"]
                                or checks["checked"] != bench.PANELS["training"] + record["queries"]
                                or checks.get("query_limit", 65536) != query_limit(mode)):
                            raise ValueError(f"unexpected one-bit coverage in {case} {mode}")
                        record["feedback_bits"] = bits
                    elif "feedback_bits" in checks:
                        raise ValueError(f"unexpected one-bit channel in {case} {mode}")
                    if args.multiple:
                        record["checked"] = checks["checked"]
                    if args.wide:
                        check_wide_probes(record, checks, mode, args.digests.get(key))
                    for counter in OPAQUE_COUNTS:
                        record[counter] = checks[counter]
                record["found"] = checks["found"]
            elif "counterexamples" in model:
                raise ValueError(f"unexpected probes in {case} {mode}")
        if "fit" in record:
            fit = record["fit"]
            panels.add((fit["input_sources"], *(fit["validation"][p]["rows_digest"] for p in bench.PANELS)))
            if len(panels) > 1:
                raise ValueError(f"teacher or panels changed for {case}")
            outputs.setdefault(fit["output_sources"], output)
        if record.get("work", 0) > 1 << 24 or record.get("queries", 0) > query_limit(mode):
            raise ValueError(f"budget exceeded for {case} {mode}")
        if fits.setdefault(mode, record) != record:
            raise ValueError(f"non-reproducible fit for {case} {mode}")
        times.setdefault(mode, []).append(elapsed)

    expr, oracle = bench.CASES[case]
    grids = {key: check_wide(args, output, oracle, panel) if panel else bench.check_grid(args, output, oracle)
             for key, output in outputs.items()}
    for mode in modes:
        row = fits[mode]
        row.update(learn_ns=times[mode], median_ms=median(times[mode]) / 1e6)
        if "fit" in row:
            grid = grids[row["fit"]["output_sources"]]
            row["grid"] = grid
            if grid["exact"] != grid["inputs"]:
                row["status"] = "mismatch"
    return dict(case=case, width=width, teacher=expr, order=order, fits={m: fits[m] for m in modes})


def summarize(runs, opaque=False):
    result = {}
    for mode in (*bench.FLAGS, *VALUE_MODES):
        rows = [r["fits"][mode] for r in runs if mode in r["fits"]]
        if not rows:
            continue
        result[mode] = dict(
            cases=len(rows),
            published=sum("fit" in r for r in rows),
            exact=sum(r["status"] == "published" for r in rows),
            outcomes=dict(Counter(r["status"] for r in rows)),
            total_median_ms=sum(r["median_ms"] for r in rows),
        )
        for key in ("work", "queries", "candidates"):
            # Validation and proof diagnostics may lack counters.
            result[mode][key] = sum(r[key] for r in rows) if all(key in r for r in rows) else None
        wide_probes = not opaque and mode in (
            *WIDE_OPAQUE, FEEDBACK, BIT, "previous+opaque", "previous+feedback", "previous+bit"
        )
        if (opaque and "+" in mode) or wide_probes:
            # A counterexample can be found even when refitting fails.
            detected = [r for r in rows if r.get("found")]
            result[mode].update(detected=len(detected), unknown=sum("found" not in r for r in rows),
                                resolved=sum(r["status"] == "published" for r in detected))
            counters = OPAQUE_COUNTS if mode.endswith(("+opaque", "+feedback", "+bit")) or wide_probes else ()
            if mode.endswith("+feedback"):
                result[mode]["teacher"] = "labels and runtime comparison orderings"
                counters += FEEDBACK_COUNTS
            if mode.endswith("+bit"):
                result[mode]["teacher"] = "labels and one parity bit from runtime comparisons"
                counters += (*FEEDBACK_COUNTS, "feedback_bits")
            if wide_probes:
                result[mode]["query_limit"] = query_limit(mode)
                counters += ("checked",)
            if mode in VALUE_MODES:
                counters += ("value_queries", "value_found")
            for key in counters:
                result[mode][key] = sum(r[key] for r in rows) if all(key in r for r in rows) else None
    return result


def regressions(runs, opaque=False, multiple=False):
    for run in runs:
        case = run["case"]
        for mode, row in run["fits"].items():
            if multiple:
                count = 2 if "_multi_two_" in case else 4 if "_multi_wide_" in case else 3
                tail = "_multi_tail_" in case
                expected = (mode in (FEEDBACK, BIT, "adaptive+guided")
                            or (mode == "previous+bit" and count == 2
                                and case not in ("u32_multi_two_48075", "u64_multi_two_102028", "u64_multi_two_123018"))
                            or (tail and mode in ("adaptive+opaque", "adaptive+opaque2x")))
                if row["status"] == "timeout":
                    yield f"{case} {mode} timed out"
                elif mode == "previous+bit" and not expected:
                    found = count - 2 if case in (
                        "u64_multi_wide_5026", "u64_multi_wide_3072",
                        "u64_multi_wide_6005", "u64_multi_wide_6025", "u32_multi_wide_10028",
                        "u32_multi_wide_13033", "u32_shared_14052", "u32_multi_wide_16059",
                        "u32_multi_wide_19022", "u32_shared_20057",
                        "u64_multi_wide_28011", "u64_multi_wide_28049", "u32_multi_wide_29086",
                        "u64_shared_38125", "u32_multi_wide_40055", "u32_mixed_41008", "u32_shared_44085",
                        "u32_multi_wide_46022", "u64_multi_wide_46009", "u64_multi_wide_46014",
                        "u64_multi_wide_46029", "u64_multi_wide_46050", "u64_multi_wide_47108",
                        "u64_shared_50018",
                        "u32_multi_wide_52010", "u64_multi_wide_52055", "u32_multi_wide_53100",
                        "u32_multi_wide_55063", "u64_multi_wide_55044",
                        "u32_multi_wide_56057", "u32_multi_wide_56060",
                        "u32_multi_wide_58026", "u64_multi_wide_58017", "u64_multi_wide_58037",
                        "u64_multi_wide_58042", "u32_shared_59008", "u32_shared_59114", "u64_multi_wide_62064",
                        "u32_shared_65042",
                        "u64_multi_wide_70044", "u64_multi_wide_70049", "u64_multi_wide_70060",
                        "u64_multi_wide_70063", "u32_multi_wide_71023", "u32_multi_wide_74033",
                        "u64_multi_wide_76052", "u32_multi_wide_77116", "u64_shared_77015",
                        "u32_shared_80033", "u32_shared_80035", "u64_shared_80034",
                        "u64_shared_80058", "u64_shared_80087",
                        "u32_multi_wide_83019", "u32_multi_wide_83104", "u32_shared_83121",
                        "u64_shared_83021", "u64_multi_wide_83077",
                        "u32_shared_89062", "u32_shared_89128", "u64_shared_89006",
                        "u64_shared_89033", "u64_multi_wide_89126",
                        "u32_shared_95083", "u64_multi_wide_95067", "u64_multi_wide_98127",
                        "u32_shared_101025", "u32_multi_wide_101058",
                        "u32_multi_wide_103030", "u32_multi_wide_104064",
                        "u32_multi_wide_106017", "u64_multi_wide_110061",
                        "u64_multi_wide_112001", "u32_shared_113125", "u64_multi_wide_113015",
                        "u32_multi_wide_116075", "u64_shared_116115",
                        "u32_multi_wide_118063", "u64_multi_wide_118029", "u32_shared_119076",
                        "u64_multi_wide_121022", "u32_multi_wide_122063",
                        "u32_multi_wide_124042", "u32_multi_wide_124062", "u32_shared_125021",
                        "u32_multi_wide_125051", "u32_multi_wide_125118",
                        "u64_multi_wide_125044", "u64_multi_wide_125080",
                        "u32_shared_128032", "u64_shared_128047", "u64_shared_128076",
                        "u64_multi_wide_130023", "u32_multi_wide_131024", "u64_multi_wide_131079",
                        "u32_multi_wide_136041", "u32_multi_wide_137001", "u64_shared_140042",
                        "u64_multi_wide_142026", "u64_multi_wide_143008", "u64_multi_wide_143068",
                        "u64_multi_wide_143114", "u64_multi_wide_145016", "u64_multi_wide_146003",
                    ) else 0
                    if (row["status"] != "mismatch" or row.get("found") != found or not row.get("feedback_bits")
                            or row["grid"]["inputs"] - row["grid"]["exact"] != count - found):
                        yield f"{case} {mode} did not reproduce the {count - found} missed exceptions"
                if expected:
                    checks = row.get("fit", {}).get("model", {}).get("counterexamples", {})
                    if (row["status"] != "published" or checks.get("corrections") != count
                            or row.get("found") != count):
                        yield f"{case} {mode} failed to resolve all {count} exceptions"
                    elif mode.endswith("+bit") and not row["feedback_bits"]:
                        yield f"{case} {mode} missing comparison bit"
                if "_mixed_" in case and mode in (FEEDBACK, BIT, "previous+bit"):
                    # The boundary pass already found (1, max - 1) before comparison queries.
                    if row.get("feedback_found") != row.get("found", 0) - 1 or row.get("opaque_found"):
                        yield f"{case} {mode} expected one early hit and the remaining hits from feedback"
                continue
            if opaque:
                if mode.endswith(("+opaque", "+feedback", "+bit")) and (row["status"] != "published" or not row.get("found")):
                    yield f"{case} {mode} failed to find and resolve the exception"
                if row["status"] == "timeout":
                    yield f"{case} {mode} timed out"
                continue
            if run["width"] > 8:
                if mode in WIDE_OPAQUE:
                    expected = "published" if mode == "adaptive+values" else "mismatch"
                    if row["status"] != expected:
                        yield f"{case} {mode} expected {expected}, got {row['status']}"
                if mode.endswith(("+guided", "+feedback", "+bit")) and row["status"] != "published":
                    yield f"{case} {mode} failed"
                if row["status"] == "mismatch" and row["grid"]["exact"] != row["grid"]["inputs"] - 1:
                    yield f"{case} {mode} missed more than the isolated pair"
                continue
            if row["status"] == "mismatch" and (case not in EXCEPTIONS or mode.endswith("+auto")):
                yield f"{case} {mode} disagrees with teacher"
            if (case in ("guarded", "weave", "xor_product", "xor_half") and mode.startswith("adaptive")
                    and row["status"] != "published"):
                yield f"{case} {mode} failed"
            if case in EXCEPTIONS and mode.endswith("+auto"):
                if row["status"] != "published" or not row.get("found"):
                    yield f"{case} {mode} did not find and resolve the exception"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--previous", help="also time an earlier Kamotsu with adaptive ranking")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=3, help="runs per ranking without extra probes")
    parser.add_argument("--probe-trials", type=int, default=3, help="runs with counterexamples enabled")
    parser.add_argument("--controls", action="store_true", help="also run four other learners once each")
    parser.add_argument("--bit", action="store_true", help="also run adaptive ranking with one comparison parity bit")
    suite = parser.add_mutually_exclusive_group()
    suite.add_argument("--multiple", action="store_true", help="compare multiple exceptions per wide teacher")
    suite.add_argument("--parity-case", action="store_true", help="compare the u32 seed 2049 parity failure, including --bit")
    suite.add_argument("--cancellations", action="store_true", help="compare all 14 remaining parity failures, including --bit")
    suite.add_argument("--close-pairs", action="store_true", help="compare two close-pair parity failures, including --bit")
    suite.add_argument("--two", action="store_true", help="compare 64 two-exception teachers, including --bit")
    suite.add_argument("--tight", action="store_true", help="compare the two u32 stress failures, including --bit")
    suite.add_argument("--random-two", action="store_true", help="compare 256 independent two-exception teachers, including --bit")
    suite.add_argument("--three", action="store_true", help="compare two paired misses and one shared-guard miss, including --bit")
    suite.add_argument("--new-three", action="store_true", help="compare the three parity misses from the next two suites, including --bit")
    suite.add_argument("--holdout-three", action="store_true", help="compare the three parity misses from the unseen suite, including --bit")
    suite.add_argument("--shared-case", action="store_true", help="compare the u64 seed 38125 shared-guard miss, including --bit")
    suite.add_argument("--guard-three", action="store_true", help="compare the u32 misses at seeds 40055, 41008 and 44085, including --bit")
    suite.add_argument("--trio-six", action="store_true", help="compare the six parity misses from --trio-holdout, including --bit")
    suite.add_argument("--six-three", action="store_true", help="compare the three parity misses from --six-holdout, including --bit")
    suite.add_argument("--next-seven", action="store_true", help="compare the seven misses from --next-holdout and --next-validation, including --bit")
    suite.add_argument("--seven-eight", action="store_true", help="compare the eight misses from --seven-holdout and --seven-validation, including --bit")
    suite.add_argument("--eight-one", action="store_true", help="compare the u32 seed 65042 shared-guard miss, including --bit")
    suite.add_argument("--nine-six", action="store_true", help="compare the six misses from --nine-holdout and --nine-validation, including --bit")
    suite.add_argument("--ten-eight", action="store_true", help="compare the eight misses from --ten-holdout and --ten-validation, including --bit")
    suite.add_argument("--eleven-five", action="store_true", help="compare the five misses from --eleven-holdout, including --bit")
    suite.add_argument("--twelve-five", action="store_true", help="compare the five misses from --twelve-holdout, including --bit")
    suite.add_argument("--thirteen-three", action="store_true", help="compare the three misses from --thirteen-holdout and --thirteen-validation, including --bit")
    suite.add_argument("--fourteen-five", action="store_true", help="compare the five misses from --fourteen-holdout and --fourteen-validation, including --bit")
    suite.add_argument("--fifteen-two", action="store_true", help="compare the two misses from --fifteen-holdout and --fifteen-validation, including --bit")
    suite.add_argument("--sixteen-five", action="store_true", help="compare the five misses from --sixteen-holdout and --sixteen-validation, including --bit")
    suite.add_argument("--seventeen-five", action="store_true", help="compare the five misses from --seventeen-holdout and --seventeen-validation, including --bit")
    suite.add_argument("--eighteen-eleven", action="store_true", help="compare the eleven misses from --eighteen-holdout and --eighteen-validation, including --bit")
    suite.add_argument("--nineteen-three", action="store_true", help="compare the three misses from --nineteen-holdout, including --bit")
    suite.add_argument("--twenty-three", action="store_true", help="compare the three misses from --twenty-holdout and --twenty-validation, including --bit")
    suite.add_argument("--twenty-one-six", action="store_true", help="compare the six misses from --twenty-one-holdout and --twenty-one-validation, including --bit")
    suite.add_argument("--wide", action="store_true", help="compare full-width exceptions with and without a vocabulary")
    suite.add_argument("--opaque", action="store_true", help="compare ten structured wide-input teachers without Core guidance")
    parser.add_argument("--jobs", type=int, default=6, help="parallel teachers, with sequential trials per teacher")
    parser.add_argument("--timeout", type=int, default=90, help="seconds per external command")
    parser.add_argument("--report", type=Path, help="save all results, including failures")
    args = parser.parse_args()
    args.compare_bit = (args.parity_case or args.cancellations or args.close_pairs or args.two
                        or args.tight or args.random_two or args.three or args.new_three or args.holdout_three
                        or args.shared_case or args.guard_three or args.trio_six or args.six_three or args.next_seven
                        or args.seven_eight or args.eight_one or args.nine_six or args.ten_eight
                        or args.eleven_five or args.twelve_five or args.thirteen_three or args.fourteen_five
                        or args.fifteen_two or args.sixteen_five or args.seventeen_five or args.eighteen_eleven
                        or args.nineteen_three or args.twenty_three or args.twenty_one_six)
    if args.compare_bit:
        args.multiple = args.bit = True
    if min(args.jobs, args.trials, args.probe_trials, args.timeout) < 1:
        parser.error("jobs, trial counts and timeout must be positive")
    if args.bit and not (args.multiple or args.wide or args.opaque):
        parser.error("--bit requires --multiple, --parity-case, --cancellations, --close-pairs, "
                     "--two, --tight, --random-two, --three, --new-three, --holdout-three, --shared-case, "
                     "--guard-three, --trio-six, --six-three, --next-seven, --seven-eight, --eight-one, "
                     "--nine-six, --ten-eight, --eleven-five, --twelve-five, --thirteen-three, --fourteen-five, "
                     "--fifteen-two, --sixteen-five, --seventeen-five, --eighteen-eleven, --nineteen-three, --twenty-three, "
                     "--twenty-one-six, --wide or --opaque")
    builds = {}
    for key in ("kamotsu", "makotoc", *(["previous"] if args.previous else [])):
        path = shutil.which(getattr(args, key))
        if not path:
            parser.error(f"could not find {key}")
        builds[key] = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    for ranking in RANKINGS:
        flags = ["--induce", "--ranking", ranking]
        bench.FLAGS[ranking] = flags
        bench.FLAGS[ranking + "+auto"] = [*flags, "--counterexamples", "auto"]
        if args.wide or args.multiple:
            bench.FLAGS[ranking + "+guided"] = [*flags, "--counterexamples", "guided"]
        if args.opaque or args.multiple:
            bench.FLAGS[ranking + "+opaque"] = [*flags, "--counterexamples", "opaque"]
    bench.FLAGS["adaptive+boundary"] = [*bench.FLAGS["adaptive"], "--counterexamples", "boundary"]
    if args.previous:
        bench.FLAGS["previous"] = bench.FLAGS["adaptive"]
        bench.FLAGS["previous+auto"] = bench.FLAGS["adaptive+auto"]
    args.panels = {}
    if args.wide or args.opaque or args.multiple:
        bench.FLAGS[FEEDBACK] = [*bench.FLAGS["adaptive"], "--counterexamples", "feedback"]
        if args.bit:
            bench.FLAGS[BIT] = [*bench.FLAGS["adaptive"], "--counterexamples", "bit"]
            if args.previous and (args.compare_bit or not args.multiple):
                bench.FLAGS["previous+bit"] = bench.FLAGS[BIT]
        if args.multiple:
            bench.FLAGS["adaptive+opaque2x"] = [*bench.FLAGS["adaptive+opaque"], "--probe-limit", "131072"]
            if args.previous and not args.compare_bit:
                for mode in ("guided", "opaque", "feedback"):
                    bench.FLAGS["previous+" + mode] = bench.FLAGS["adaptive+" + mode]
        bench.CASES.clear()
        if args.twenty_one_six:
            cases = twenty_one_six_cases()
        elif args.twenty_three:
            cases = twenty_three_cases()
        elif args.nineteen_three:
            cases = nineteen_three_cases()
        elif args.eighteen_eleven:
            cases = eighteen_eleven_cases()
        elif args.seventeen_five:
            cases = seventeen_five_cases()
        elif args.sixteen_five:
            cases = sixteen_five_cases()
        elif args.fifteen_two:
            cases = fifteen_two_cases()
        elif args.fourteen_five:
            cases = fourteen_five_cases()
        elif args.thirteen_three:
            cases = thirteen_three_cases()
        elif args.twelve_five:
            cases = twelve_five_cases()
        elif args.eleven_five:
            cases = eleven_five_cases()
        elif args.ten_eight:
            cases = ten_eight_cases()
        elif args.nine_six:
            cases = nine_six_cases()
        elif args.eight_one:
            cases = eight_one_cases()
        elif args.seven_eight:
            cases = seven_eight_cases()
        elif args.next_seven:
            cases = next_seven_cases()
        elif args.six_three:
            cases = six_three_cases()
        elif args.trio_six:
            cases = trio_six_cases()
        elif args.guard_three:
            cases = guard_three_cases()
        elif args.shared_case:
            cases = shared_case()
        elif args.holdout_three:
            cases = holdout_three_cases()
        elif args.new_three:
            cases = new_three_cases()
        elif args.three:
            cases = three_cases()
        elif args.tight:
            cases = tight_cases()
        elif args.random_two:
            cases = random_two_cases()
        elif args.close_pairs:
            cases = close_pair_cases()
        elif args.two:
            cases = two_cases()
        elif args.cancellations:
            cases = cancellation_cases()
        elif args.multiple:
            cases = multiple_cases(args.parity_case)
        else:
            cases = opaque_cases() if args.opaque else wide_cases()
        for case, width, expr, oracle, panel in cases:
            bench.CASES[case] = (expr, oracle)
            args.panels[case] = (width, panel)
    else:
        bench.CASES.update(guarded=GUARDED, **EXCEPTIONS)
    completed = {}
    report = dict(host=platform.platform(), builds=builds, timeout=args.timeout, jobs=args.jobs)
    print("case         mode              status            ms       work queries  found grid-exact", flush=True)
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        if args.wide:
            args.digests = wide_vocabularies(Path(tmp))
            report["probe_values_digests"] = args.digests
        futures = [pool.submit(measure, args, Path(tmp) / case, case, i) for i, case in enumerate(bench.CASES)]
        for future in as_completed(futures):
            run = future.result()
            case = run["case"]
            completed[case] = run
            for mode, row in run["fits"].items():
                print(f"{case:12} {mode:17} {row['status']:11} {row['median_ms']:8.1f}"
                      f" {row.get('work', '-'):>10} {row.get('queries', '-'):>7}"
                      f" {row.get('found', '-'):>6} {row.get('grid', {}).get('exact', '-')}", flush=True)
            report["runs"] = [completed[c] for c in bench.CASES if c in completed]
            report["summary"] = summarize(report["runs"], args.opaque)
            if args.multiple and args.bit and not args.compare_bit:
                # Exclude the eight near-maximum teachers solved by label-only probing.
                report["hard_summary"] = summarize([r for r in report["runs"] if "_multi_tail_" not in r["case"]])
            report["regressions"] = list(regressions(report["runs"], args.opaque, args.multiple))
            if args.report:
                temporary = args.report.with_suffix(".partial")
                temporary.write_text(json.dumps(report, indent=2) + "\n")
                temporary.replace(args.report)
    print(json.dumps(report["summary"], indent=2))
    if report["regressions"]:
        raise SystemExit("\n".join(report["regressions"]))


if __name__ == "__main__":
    main()
