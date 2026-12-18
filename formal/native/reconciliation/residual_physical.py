"""Generate one shared addressed scalar graph for all four residual cuts.

The caller supplies the complete, pinned linked symbol. The only summary
is 171..748, the separately qualified vector selector. Only literals,
program counters and the graph are generated. Lean decodes the words,
checks each taken branch destination and interprets both continuations.
"""
from pathlib import Path
from hashlib import sha256
import struct

HERE = Path(__file__).resolve().parent
NS = "A64.Residual.Physical"
PRINTS = {
    "ResidualPhysical": (NS, ""),
    "ResidualPhysicalStep": (NS, ""),
    "ResidualPhysicalCode": (NS, ""),
    "ResidualPhysicalAddresses": (NS, "locations indexed roundtrip"),
    "ResidualPhysicalFast": (NS, "regular mixed"),
    "ResidualPhysicalChecked": (NS, "checked"),
    "ResidualPhysicalEntry": (NS, "entry"),
    "ResidualPhysicalAgreement": (NS, "equations agreement"),
}
CUTS = {84: "checked", 761: "regular", 805: "mixed"}
SAMPLE = "f467c1ebd7088492a30edb4daeee27900419bd1ded103b59f92ec229ec5cd7ba"


def target(pc, w):
    if w >> 26 == 5:
        delta, bits = w, 26
    elif w & 0xfff80000 == 0x37000000:
        delta, bits = w >> 5, 14
    elif w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:
        delta, bits = w >> 5, 19
    else:
        return None
    sign = 1 << (bits - 1)
    return pc + ((delta & (2*sign-1)) ^ sign) - sign


def graph(words):
    if len(words) != 989 or any(type(w) is not int or not 0 <= w < 2**32 for w in words):
        raise ValueError("expected a 989-word residual kernel")
    if sha256(struct.pack("<578I", *words[171:749])).hexdigest() != SAMPLE:
        raise ValueError("changed vector summary")
    scalar = set(range(989)) - set(range(171, 749))
    edges = {j: target(j, words[j]) for j in scalar}
    blocks = {0, *CUTS, 171, 749}
    for j, to in edges.items():
        if to is not None:
            blocks.update((j+1, to))
    if not blocks <= scalar | {171} or words[988] != 0xd65f03c0:
        raise ValueError("invalid target or return")
    lines = ["import ResidualPhysicalStep", f"namespace NiuePay.{NS}",
             "open NiuePay.Batch Adaptive", "set_option autoImplicit false"]
    seen, active = set(), set()

    def link(pc):
        if pc in CUTS:
            return "loop ctx ." + CUTS[pc]
        build(pc)
        return f"at{pc} ctx"

    def build(pc):
        if pc in active:
            raise ValueError("unexpected cycle")
        if pc in seen:
            return
        active.add(pc)
        body = [f"def at{pc} (ctx : Context) (s : CPU) : Option Stop := do"]
        j = pc
        while True:
            if j == 171:
                body += ["  let s ← sample ctx s", f"  {link(749)} s"]
                break
            word = hex(words[j])
            if j == 988:
                body.append(f"  finish ctx s {word}")
                break
            to = edges[j]
            if to is not None:
                yes = link(to)
                no = "fun _ => none" if words[j] >> 26 == 5 else link(j+1)
                body.append(f"  jump ctx s {j} {word} {to} ({yes}) ({no})")
                break
            body.append(f"  let s ← step ctx s {word}")
            j += 1
            if j in blocks:
                body.append(f"  {link(j)} s")
                j -= 1
                break
        seen.update(range(pc, j+1))
        active.remove(pc)
        lines.extend(["", *body])

    for pc in (0, *CUTS):
        build(pc)
    if seen != scalar | {171}:
        raise ValueError("incomplete addressed graph")
    lines.append(f"end NiuePay.{NS}")
    return ("\n".join(lines) + "\n").encode()


def modules(words):
    return {name: graph(words) if name == "ResidualPhysicalCode"
            else (HERE / (name + ".lean")).read_bytes() for name in PRINTS}
