#!/usr/bin/env python3
"""Prepare a disposable 0.2 reconciliation release with a zero-waiver payment path."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import carry
import mixes
import verify

HERE = Path(__file__).resolve().parent


def rejection(driver, code):
    # Retarget the original conservation and waiver tests. Also exercise
    # precedence when a payment or unknown kind violates two rules at once.
    text = driver.read_text(encoding="utf-8")
    # A conserved payment with a nonzero waiver reaches the end of
    # the waiver branch. Remove the refusal and the fast comparison.
    waiver = "            return 3;\n        }\n        if s != c {\n            return 1;\n        }"
    for old, new in [
        ("    if c + w != s {", "        if s != c {"),
        ("    if c + w > s {", "        if s < c {"),
        (r'old="        if w != 0 {\n            return 3;\n        }\n",' + '\n        new="",',
         'old=' + repr(waiver) + ',\n        new="        }",'),
    ]:
        mixes.require(text.count(old) == 1, "unexpected payment control")
        text = text.replace(old, new)
    extra = []
    for name, anchor, replace in [
        ("maintenance-conservation", "        if c + w != s {\n            return 1;",
         "        if c + w > s {\n            return 1;"),
        ("waiver-priority", "            if c + w != s {\n                return 1;",
         "            if c + w != s {\n                return 3;"),
        ("kind-priority", "    if c + w != s {\n        return 1;\n    }\n    6",
         "    if c + w != s {\n        return 6;\n    }\n    6"),
        ("wrong-counter", "        if t.payment_receipts == 18446744073709551615 {",
         "        if t.maintenance_receipts == 18446744073709551615 {\n            return 4;\n        }\n"
         "        if t.payment_receipts == 18446744073709551615 {"),
        ("false-overflow", "        let a5 = add_wide(t.payment_collected, c);",
         "        if t.payment_collected.hi == 18446744073709551615 {\n            return 5;\n        }\n"
         "        let a5 = add_wide(t.payment_collected, c);"),
        ("false-shape", "    let len = kind.len();",
         "    let len = kind.len();\n    if len == 1 {\n        return Outcome { accepted: 0, code: 7 };\n    }"),
    ]:
        mixes.require(code.count(anchor) == 1, "nonunique anchor for " + name)
        extra.append(dict(name=name, what="incorrect rejection or priority for " + name,
                          file="src/reconciliation.mkt", function="reconciliation::" +
                          ("record_batch" if name == "false-shape" else "record_one"),
                          old=anchor, new=replace))
    text = text.replace("MUTANTS = [", "MUTANTS = [\n" + "".join(
        "    " + repr(x) + ",\n" for x in extra))
    driver.write_text(text, encoding="utf-8")


def from_checkout(checkout, out):
    """Reproduce the same source without any previously archived executable."""
    with TemporaryDirectory(prefix="pay-source-") as tmp:
        base = Path(tmp)
        (base / "src").mkdir()
        files = []
        for name, role in verify.SOURCES.items():
            data = (checkout / name).read_bytes()
            if role == "manifest":
                for old, new in [(b'makoto = "0.1.0"', b'makoto = "0.2.0"'),
                                 (b'proof_profile = "makoto-linear/3"', b'proof_profile = "makoto-linear/4"')]:
                    data = data.replace(old, new)
            files.append({"path": name, "role": role, "digest": verify.identifier("source", data)})
            (base / name).write_bytes(data)
        verify.expect("original package", verify.identifier("source-tree", verify.canonical(files)), verify.TREE)
        for name, digest in mixes.SOURCES.items():
            if name.endswith(".rs"):
                data = (checkout / "selfcheck" / name).read_bytes()
                (base / name).write_bytes(data)
                mixes.require(mixes.digest(base / name) == digest, "changed driver " + name)
        (base / "mutants.py").write_bytes((checkout / "rejection/mutants.py").read_bytes())
        carry.materialize(base, base, out, base / "mutants.py")
    specialize(out, True)


def prepare(base, out, mutants=None):
    carry.prepare(base, out, mutants)
    specialize(out, mutants is not None)


def specialize(out, mutants):
    path = out / "src/reconciliation.mkt"
    text = path.read_text(encoding="utf-8")
    row = (HERE / "pay.mkt").read_text(encoding="utf-8")
    start = text.index("pub fn record_one(")
    end = text.index("\n}\n", start) + 3
    mixes.require(row.startswith(text[start:text.index("\n", start) + 1])
                  and row.endswith("\n}\n") and row.count("\n}\n") == 1,
                  "changed record_one signature or extent")
    code = text[:start] + row + text[end:]
    path.write_text(code, encoding="utf-8")
    # Keep the original clauses. These extra postconditions fix diagnostic
    # precedence and require evidence of overflow on the actual receipt.
    spec = out / "src/reconciliation.spec.mkt"
    contract = spec.read_text(encoding="utf-8")
    one, batch = (HERE / "pay.spec.mkt").read_text(encoding="utf-8").split("\n\n")
    for anchor, extra in [("    ensures result <= 6", one),
                          ("    ensures result.code <= 7", batch.rstrip())]:
        mixes.require(contract.count(anchor + "\n") == 1, "changed contract " + anchor)
        contract = contract.replace(anchor + "\n", anchor + "\n" + extra + "\n")
    spec.write_text(contract, encoding="utf-8")
    if mutants:
        rejection(out / "rejection/mutants.py", code)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--mutants", type=Path, help="original rejection/mutants.py")
    parser.add_argument("--checkout", action="store_true",
                        help="read a NiuePay source directory with selfcheck/ and rejection/")
    args = parser.parse_args()
    if args.checkout:
        if args.mutants:
            parser.error("--checkout uses its own rejection/mutants.py")
        from_checkout(args.base, args.out)
    else:
        prepare(args.base, args.out, args.mutants)
