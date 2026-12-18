"""Project the regular row blocks of the 989-word residual kernel into Lean.

The two exits use the common success, failure, invalid and stores blocks
in ResidualCode. Only this loop jumps backward to a separate increment.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRINTS = {
    "ResidualRegularCode": ("A64.Residual.Regular", ""),
    "ResidualRegular": ("A64.Residual.Regular", "regularLifted"),
    "ResidualRegularAgreement": ("A64.Residual.Regular", "regularEq"),
}

# Each half-open slice includes the branch that terminates its basic block.
BLOCKS = {
    "bump": (758, 761), "load": (761, 769), "kindZero": (769, 770),
    "maintCheck": (770, 777), "maintCredit": (777, 782),
    "equalFees": (782, 784), "payCheck": (784, 793), "payCredit": (793, 799),
    "unknownReason": (878, 884), "maintReason": (884, 888),
    "refuseReason": (888, 891), "lessFees": (891, 892),
    "restore": (894, 895), "payReason": (895, 900),
}


def modules(words):
    if len(words) != 989 or any(type(w) is not int or not 0 <= w < 2**32 for w in words):
        raise ValueError("expected 989 ARM64 words")
    lines = ["import ResidualAgreement", "namespace NiuePay.A64.Residual.Regular"]
    for name, (start, stop) in BLOCKS.items():
        values = ", ".join(f"0x{w:08x}" for w in words[start:stop])
        lines.append(f"def {name} : List Nat := [{values}]")
    lines.append("end NiuePay.A64.Residual.Regular")
    code = ("\n".join(lines) + "\n").encode()
    return {name: code if name == "ResidualRegularCode" else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}
