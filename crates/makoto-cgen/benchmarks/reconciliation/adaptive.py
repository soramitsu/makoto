#!/usr/bin/env python3
"""Derive the two validation paths from a verified deferred-maintenance package."""
import argparse
from pathlib import Path

import delta
import grouped
import mixes

HERE = Path(__file__).resolve().parent
BASE = {
    "Kamotsu.toml": "fe2d0dc9969b94843945bcb88d69de334536fc8a99c146708b76020d7b00edd3",
    "src/reconciliation.mkt": "950ec010e61ac1ef690191ebbed5d7483120233762cfda6d7ef18a5c84191ca6",
    "src/reconciliation.proof.mkt": "08cf7122bdaf06d578f1d994fbad3347e246ce165374efd4812798d2a003b905",
    "src/reconciliation.spec.mkt": "4853eba0f09efdf3e8f09b0370b5f0b3f5c85f885d2da30421211530d0819e18",
}
SOURCES = {
    **BASE,
    "src/reconciliation.mkt": "8bff783e18cc7578da9b13a0b6f75f554997b297eadb0415732f6f19d0ac0bc4",
    "src/reconciliation.proof.mkt": "75579e1f61c8c103fcbc6653fbfbad1ba173bf21ca4b6a1a01e2832e2b801c33",
}


def implementation(source):
    # Both paths establish the same row contract. The only additional
    # arithmetic fact is the identity element for the inactive additions.
    guard = "    requires x.hi < u64::MAX\n"
    source = grouped.once(source, guard, guard + "    ensures v == 0 ==> result == x\n")
    start = source.index("fn record_room(")
    body = source.index("    let b0 =", start)
    batch = source.index("pub fn record_batch(", body)
    additions = (HERE / "adaptive.mkt").read_text()
    split = additions.index("// A short kind-only sample")
    header = grouped.once(source[start:body], "remaining: usize)", "remaining: usize, mixed: bool)")
    choose = """    if mixed {
        return record_mixed(&mut t, k, s, c, w, n, ac, af, f, remaining);
    }
"""
    source = (source[:start] + additions[:split] + header + choose + source[body:batch]
              + additions[split:] + "\n" + source[batch:])
    call = "    if has_room(acc, len) {\n"
    source = grouped.once(source, call, call + "        let mixed = mixed_kinds(&kind);\n")
    source = grouped.once(source, "flags[i], len - i);", "flags[i], len - i, mixed);")
    step = "                    assert sum_kind(kind, collected, 1, i as int + 1) == sum_kind(kind, collected, 1, i as int) + c as int;"
    return grouped.once(source, step, "                    payment_sum_step(kind, collected, i as int, c);\n" + step)


def prepare(base, out):
    mixes.check_inputs(base, delta.fixture(base))
    files = {}
    for name, expected in BASE.items():
        raw = (base / "package" / name).read_bytes()
        mixes.require(mixes.sha256(raw).hexdigest() == expected, "different delta input " + name)
        files[name] = raw
    key = "src/reconciliation.mkt"
    files[key] = implementation(files[key].decode()).encode()
    files["src/reconciliation.proof.mkt"] += (HERE / "adaptive.proof.mkt").read_bytes() + b"\n"
    for name, expected in SOURCES.items():
        mixes.require(mixes.sha256(files[name]).hexdigest() == expected, "different adaptive source " + name)
    for name in ("oracles.rs", "selfcheck.rs", "timing.rs"):
        files["selfcheck/" + name] = (base / name).read_bytes()
    out.mkdir()
    for name, raw in files.items():
        path = out / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(raw)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.base, args.out)
