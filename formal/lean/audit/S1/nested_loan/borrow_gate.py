"""Relate the two emitted verification-condition inventories to the executable sequence check."""
from hashlib import sha256
import json
import sys

import borrow_chain as chain
import borrow_sequence as sequence

PINS = sequence.PINS
INVENTORIES = sequence.INVENTORIES
cases = sequence.cases
DECLARATIONS = "41eb46c8455ff6e0e9a4644968d6293240127efb57098e27b005fb085add2c30"
CHANGED = {
    12: ("main::relay#s7.bounds.1", "(1 : Int) < (Makoto.Seq.len x4_p.f_right.f_bytes)"),
    13: ("main::relay#s8.bounds.1", "t3_0 = (1 : Int)"),
}


def statements(inputs, name, definitions):
    raw, inventory, _ = inputs[name]
    if sha256(raw).hexdigest() != PINS[name] or sha256(inventory).hexdigest() != INVENTORIES[name]:
        raise ValueError("unreviewed projection or theorem text")
    info = json.loads(inventory)
    rows = [(g["id"], g["digest"], g["statement"]) for g in info["goals"]]
    chain.production.verified_statements(definitions, rows)
    if len(rows) != 16 or len(set(g[0] for g in rows)) != 16:
        raise ValueError("different theorem count or duplicate id")
    return rows


def inventory(k):
    return " ∧ ".join(f"goal{i} {k}" if i in CHANGED else f"goal{i}" for i in range(1, 17))


def statements_at(rows):
    return " ∧\n".join(f"({row[2]})" for row in rows)


def claims(inputs):
    definitions = (chain.HERE/"Definitions.lean.inc").read_text()
    if sha256(definitions.encode()).hexdigest() != DECLARATIONS:
        raise ValueError("review changed declarations before interpreting claims")
    positive, negative = (statements(inputs, name, definitions) for name in ("Series", "Late"))
    code = ["import Makoto.V2\n"+definitions,
            "namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Claims",
            "set_option maxRecDepth 32768", "set_option maxHeartbeats 9000000"]
    for n, (left, right) in enumerate(zip(positive, negative, strict=True), 1):
        statement = left[2]
        if n in CHANGED:
            key, original = CHANGED[n]
            other = original.replace("(1 : Int)", "(6 : Int)")
            if not (key == left[0] == right[0] and statement.count(original) == 1
                    and statement.replace(original, other) == right[2]):
                raise ValueError("destination does not match the two inventories")
            statement = statement.replace(original, original.replace("(1 : Int)", "(k : Int)"))
        elif left != right:
            raise ValueError("unexplained change outside the destination")
        bind = " (k : Nat)" if n in CHANGED else ""
        code.append(f"def goal{n}{bind} : Prop := {statement}")
    code.append(f"def Obligations (k : Nat) := {inventory('k')}")
    for name, rows, k in (("Series", positive, 1), ("Late", negative, 6)):
        code.append(f"def {name} : Prop := {statements_at(rows)}")
        code.append(f"theorem exact{name} : {name} = Obligations {k} := rfl")
    code.append("end Makoto.S1.Loans.Nested.Borrow.Sequence.Claims\n")
    return "\n\n".join(code)


def generate(inputs):
    return {**sequence.generate(inputs), "BorrowClaims": claims(inputs)}


MODULES = sequence.MODULES + ["BorrowSequenceGate", "BorrowIndex", "BorrowClaims",
                              "BorrowIndexClaims", "BorrowIndexLinks"]
GENERAL = "passes required accepts_iff accepted acceptedBytes".split()
EXAMPLES = """
Demo.validAt Demo.coveredAt Demo.probeStarts Demo.failsAt Demo.actualBound Demo.exactAt
Claims.exactSeries Claims.exactLate Claims.sufficient Claims.necessary Claims.bounds
Demo.equivalent Demo.seriesAgreement Demo.lateAgreement
""".split()
NAMES = ["Loans.Nested.Borrow.Sequence."+key for key in GENERAL+EXAMPLES]


if __name__ == "__main__":
    term = "Makoto.Proof.Termination"
    chain.check.SUPPORT[term] = chain.check.LEAN/"Makoto"/"Proof"/"Termination.lean"
    chain.SUPPORT.extend([term, "Makoto.V2"])
    chain.main(sys.modules[__name__])
