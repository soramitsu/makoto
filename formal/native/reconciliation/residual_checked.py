"""Bind the checked cut to the full 989-word linked residual kernel.

Generate straight-line sequences of literal words with explicit continuations.
Lean decodes the instructions, including all branch displacements. An edge
outside the declared successor set returns none.
"""
from hashlib import sha256
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
BATCH = "6ed1ba9ee33c19c0bc461e68286f27493caf2a75333586ff72831f9a99062c59"
COLLECTED = "d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180"
LEADING = "9baf39932e17a3bc5dd23e142d7857de4ec81f5c544c26f7792f59b8c6a367e1"
PRINTS = {
    "ResidualCheckedMachine": ("A64.Residual.Checked", ""),
    "ResidualCheckedCode": ("A64.Residual.Checked", ""),
    "ResidualCheckedTree": ("A64.Residual.Checked", "lifted"),
    "ResidualCheckedAgreement": ("A64.Residual.Checked", "checkedEq"),
}
# End-exclusive runs. Offsets are instruction counts from record_batch.
RUNS = ((84, 171), (900, 904), (930, 976))


def modules(words):
    if (len(words) != 989 or any(type(w) is not int or not 0 <= w < 2**32 for w in words)
            or sha256(struct.pack("<989I", *words)).hexdigest() not in (BATCH, LEADING, COLLECTED)):
        raise ValueError("unrecognized residual batch")
    lines = ["import ResidualCheckedMachine", "namespace NiuePay.A64.Residual.Checked",
             "open NiuePay.Batch", "set_option autoImplicit false"]
    # Each block ends just before the next key. None marks a straight
    # fallthrough. Every other terminator is decoded using its actual PC.
    edges = {
        84: 134, 92: 930, 93: 937, 95: 953, 99: 959, 100: 900,
        102: 961, 118: 961, 119: 961, 120: 84, 133: 165,
        134: 939, 135: 949, 139: 957, 140: 957, 143: 957, 146: 900,
        148: 902, 152: 902, 156: 84, 165: 970, 900: 967, 902: 967,
        930: 945, 937: 967, 939: None, 945: 967, 949: 967, 953: 967,
        957: 967, 959: 967, 961: None, 967: None, 970: None,
    }
    destinations = {84: "backedge", 976: "finish"}
    coverage = set()
    for begin, end in reversed(RUNS):
        stop = end
        for start in sorted((j for j in edges if begin <= j < end), reverse=True):
            target = edges[start]
            sequential = stop - (target is not None)
            block = [f"  let a ← update r a {hex(words[j])}" for j in range(start, sequential)]
            if target is None:
                block.append("  " + destinations[stop] + " a")
            else:
                next_pc = f"if j = {target} then {destinations[target]} else "
                if stop in destinations:
                    next_pc += f"if j = {stop} then {destinations[stop]} else "
                block.append(f"  jump (fun j => {next_pc}fun _ => none) {stop-1} {hex(words[stop-1])} a")
            lines.extend([f"private def at{start} (r : Row) (a : CPU) : Option Adaptive.Stop := do",
                          *block, ""])
            coverage.update(range(start, stop))
            if start != 84:
                destinations[start] = f"at{start} r"
            stop = start
    if coverage != {j for x, y in RUNS for j in range(x, y)}:
        raise ValueError("incomplete checked word coverage")
    lines += ["def checked (n : Lengths) (_s d : Totals) (i : Word) (r : Row) : Option Adaptive.Stop :=",
              "  at84 r (initial n d i)", "end NiuePay.A64.Residual.Checked"]
    return {name: ("\n".join(lines) + "\n").encode() if name == "ResidualCheckedCode" else
            (HERE / (name + ".lean")).read_bytes() for name in PRINTS}
