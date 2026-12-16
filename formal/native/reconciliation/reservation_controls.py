"""Execute deliberately altered reservation instructions without changing the relink.

Supply a trusted, already checked image. Each mutation affects one decoded
word on a reached path. Only the interpreter runs the edited words.
"""
if __package__:
    from . import reservation_run as run
else:
    import reservation_run as run

# Interval and index of the malloc that should fail (None means success).
EMPTY = (0, 0, None)
CAPPED = (65535, (1 << 64) - 1, None)


def request(fail=None):
    return 7, 255, fail


# Instruction index, original, replacement, input, label, required diagnostic.
EDITS = {
    "bounded": (
        (5, 0xa9057bfd, 0xa90573fd, EMPTY, "save X28 instead of LR", "bounded save"),
        (12, 0xad0603e0, 0xad0503e0, EMPTY, "leave last ledger pair uninitialized", "uninitialized stack load"),
        (13, 0x910383f3, 0x9103a3f3, request(), "shift X19 column base", "caller bank"),
        (16, 0x529fffe8, 0x529fffc8, CAPPED, "cap requests at 65534", "reservation arguments"),
        (19, 0x910683e0, 0x910663e0, request(), "move output back one word", "reservation arguments"),
        (21, 0xf940d3e8, 0xf940d7e8, request(0), "read alignment as sentinel", "caller edge"),
        (22, 0x3ccc8260, 0x3ccc0260, request(1), "reload Q0 from the tag", "reloaded error"),
        (24, 0x54001ec0, 0x54001ec1, request(2), "invert outer failure branch", "caller edge"),
    ),
    "scratch": (
        (4, 0xa9117bfd, 0xa9117bfc, request(0), "save X28 instead of FP", "scratch save"),
        (7, 0xa900a3ff, 0xa900a3e8, EMPTY, "claim capacity without storage", "column header 0"),
        (10, 0x52800109, 0x52800029, EMPTY, "misalign empty word pointers", "column header 1"),
        (21, 0xb50000e1, 0xb40000e1, request(), "skip first five reservations", "allocation size"),
        (35, 0x52800025, 0x52800045, request(), "double first element width", "allocation size"),
        (40, 0x3cc08280, 0x3cc00280, request(3), "pack result tag into Q0", "failure Q0"),
        (44, 0xa900a3f3, 0xa900a3ff, request(1), "erase first acquired capacity", "column header 0"),
        (81, 0x91018100, 0x9101e100, request(5), "reserve count in the next header", "column header 4"),
        (88, 0xaa0103e9, 0xaa0003e9, request(4), "repeat low count error limb", "failure Q0"),
        (149, 0x3c808000, 0x3c810000, request(6), "shift error store by one word", "uninitialized stack load"),
        (150, 0x92800008, 0xd2800008, request(7), "publish zero failure tag", "caller edge"),
        (152, 0x910023e0, 0x910043e0, request(1), "advance local drop argument", "wrong release"),
        (153, 0x97ffe8d4, 0x14000001, request(7), "bypass partial destruction", "release count"),
        (157, 0xa94e6ffc, 0xa94e73fb, request(0), "exchange restored X27 and X28", "restored bank"),
        (166, 0x52800025, 0x52800105, CAPPED, "allocate flags as words", "allocation size"),
        (186, 0x3cc083e0, 0x3cc103e0, request(), "copy pointer as first capacity", "column header 0"),
        (192, 0x17ffffda, 0x17ffffd8, request(), "drop transferred storage on success", "wrong release"),
    ),
    "finish_grow": (
        (69, 0xaa1403e0, 0xaa0403e0, request(), "pass alignment as malloc size", "allocation size"),
        (71, 0xb4000080, 0xb5000080, request(0), "accept null allocation", "extra allocation"),
        (73, 0xf9000660, 0xf9000a60, request(), "misplace successful pointer", "uninitialized stack load"),
        (75, 0xf9000675, 0xf9000674, request(2), "return size instead of alignment", "failure Q0"),
        (78, 0xf8296a74, 0xf8296a75, request(0), "return alignment instead of size", "failure Q0"),
    ),
    "try_reserve_exact": (
        (4, 0x54000189, 0x54000188, request(4), "skip required count growth", "allocator stack"),
        (25, 0xf94007e8, 0xf9400be8, request(4), "read count result from wrong word", "extra allocation"),
        (28, 0xa94107e0, 0xa94103e1, request(4), "exchange count error limbs", "failure Q0"),
        (31, 0xa9002293, 0xa900229f, request(5), "store zero count capacity", "column header 4"),
        (32, 0x92800000, 0xd2800000, request(), "fail a successful count reserve", "read clobbered register"),
    ),
    "drop": (
        (4, 0xf9400008, 0xf9400808, request(1), "test length instead of capacity", "release count"),
        (6, 0xf9400660, 0xf9400260, request(1), "release capacity instead of pointer", "wrong release"),
        (10, 0xf9401260, 0xf9400660, request(2), "release first pointer twice", "wrong release"),
        (14, 0xf9401e60, 0xf9402a60, request(4), "release fourth before third", "wrong release"),
        (29, 0xb4000068, 0xb5000068, request(7), "skip seventh live allocation", "release count"),
        (33, 0xb40000a8, 0xb50000a8, request(0), "tail release empty flags", "wrong release"),
    ),
}


def check(image):
    """Require each changed word to reach its intended semantic rejection."""
    paths, labels = {}, []
    for name, edits in EDITS.items():
        base, words = image[name]
        for index, before, after, inputs, label, reason in edits:
            if inputs not in paths:
                paths[inputs] = set(run.simulate(image, *inputs)["trace"])
            run.require((name, index) in paths[inputs], "unreached mutation " + label)
            run.require(words[index] == before != after, "stale mutation " + label)
            run.decode(base + 4*index, after)  # Reject malformed test instructions.
            candidate = words.copy()
            candidate[index] = after
            try:
                run.simulate({**image, name: (base, candidate)}, *inputs)
            except ValueError as error:
                run.require(str(error) == reason, f"wrong rejection for {label}: {error}")
                labels.append(label)
            else:
                raise ValueError("accepted changed reservation " + label)
    run.require(len(set(labels)) == len(labels), "duplicate reservation label")
    return labels
