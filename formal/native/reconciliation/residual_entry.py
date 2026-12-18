"""Reify the residual scalar entry, including both empty publication paths.

The caller identifies the complete linked body. Here only the frame,
pointer loads, selector internals and ABI return sequence are opaque. Keep
their exact boundaries and bytes pinned, independent of branch decoding.
"""
from hashlib import sha256
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
PRINTS = {
    "ResidualEntryCode": ("A64.Residual.Entry", ""),
    "ResidualEntry": ("A64.Residual", ""),
    "ResidualEntryProof": ("A64.Residual", "entryLifted entryEq"),
}

OPAQUE = {
    (24, 36): "3891f084028ecd893c6a69446846d4f89d74ec9c4863a98f19e959b090de86f9",
    (39, 47): "b5d2554f4202e32862e6599bf028e5fe02f0d8fb311e9c1c33c05963f46958b1",
    (171, 749): "f467c1ebd7088492a30edb4daeee27900419bd1ded103b59f92ec229ec5cd7ba",
    (976, 989): "0d30f1f068f9c69fd7c8031e4548eb488fc8e1a7ca5d0cb0c9804ceae7aae6e2",
}

BLOCKS = (
    (0, 6), (6, 9), (9, 12), (12, 15), (15, 18), (18, 21), (21, 24),
    (36, 39), (47, 58), (58, 60), (60, 62), (62, 64), (64, 66),
    (66, 68), (68, 70), (70, 75), (75, 76), (76, 82), (82, 83),
    (83, 84), (165, 171), (749, 751), (751, 758), (799, 805),
    (853, 878), (970, 972), (972, 976),
)


def code(words):
    if len(words) != 989 or any(type(w) is not int or not 0 <= w < 2**32 for w in words):
        raise ValueError("unexpected residual word stream")
    for (start, end), digest in OPAQUE.items():
        raw = struct.pack(f"<{end-start}I", *words[start:end])
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"different opaque entry block at word {start}")
    lines = ["import AdaptiveInduction", "namespace NiuePay.A64.Residual.Entry"]
    for start, end in BLOCKS:
        body = ", ".join(f"0x{w:08x}" for w in words[start:end])
        lines.append(f"def w{start} : List Nat := [{body}]")
    lines.append("end NiuePay.A64.Residual.Entry")
    return ("\n".join(lines) + "\n").encode()


def modules(words):
    return {name: code(words) if name == "ResidualEntryCode" else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}
