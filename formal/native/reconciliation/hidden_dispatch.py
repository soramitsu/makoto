#!/usr/bin/env python3
"""Project the pinned decoder tests onto the exact edges in HiddenGraph.

This is a maintainer-side input reader. Lean independently determines
which of the projected clauses are impossible on the measured fetches.
Parsing C and identifying necessary conditions for each branch remain
trusted. Earlier clauses and the SEE guard may remove more matches.
"""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re

if __package__:
    from . import vector_hidden as hidden
else:
    import vector_hidden as hidden

HERE = Path(__file__).resolve().parent
check, read = hidden.check, hidden.read_regular
MODULE = "HiddenDispatchData"
DATA_SHA = "9cd411411343024440ed90e7a68ca8340e38518b82bdff254d0ce19a6347f335"
PRINTS = {
    MODULE: (MODULE, ""),
    "HiddenDispatch": ("HiddenDispatch", "matchBits bitmap modeBit deniedBit layout impossible "
                       "noClause possible edge represented inactive unrestricted ungated mention "
                       "bounded effects dispatch scopeOn scope restrictedOn restricted "
                       "publication controls"),
}


def digest(data):
    return sha256(data).hexdigest()


def model(snapshot):
    zipped = read(snapshot, 19_000_000, "invalid model snapshot")
    check(digest(zipped) == hidden.vector_sail.SNAPSHOT, "different decoder snapshot")
    src = gzip.decompress(zipped)
    check(digest(src) == hidden.vector_sail.MODEL, "different generated model")
    return src


def mode_tests(body):
    """Check each encoding comparison and its matching call and next case."""
    targets = {"A64": "zExecuteA64", "A32": "zExecuteA32",
               "T16": "zExecuteT16", "T32": "zExecuteT32__1"}
    clauses = re.findall(r"if \(\(z__(\w+) != zenc\)\) goto (case_\d+);(.*?)\n  \2: ;", body, re.S)
    check([key for key, _, _ in clauses] == list(targets), "different encoding guards")
    for key, _, actions in clauses:
        check(re.findall(r"= (zExecute\w+)\(", actions) == [targets[key]],
              "encoding dispatched to another implementation")
    check(set(targets.values()) == hidden.A32 | {"zExecuteA64"}, "inconsistent A32 gate")


def rows(src, support):
    """Rederive IDs from the pinned C. No supplied name-to-key map is trusted."""
    check(digest(hidden.lean_source(support)) == hidden.REGISTERS_SHA and
          digest(hidden.graph_source(support)) == hidden.GRAPH_SHA, "wrong hidden inputs")
    spans = hidden.boundaries(src)
    start, end = spans[b"z__TryDecodeExecute"]
    mode_tests(src[start:end].decode())
    names = hidden.declarations(src)
    edges, refs, escaped, helpers = hidden.identifiers(src, spans, names)
    patterns = hidden.decoder_patterns(src, spans, edges)
    words = {w for _, w in support["sites"]}
    kept = {name for name, (mask, arg, _) in patterns.items()
            if any(w & mask == arg for w in words)}
    check(len(kept) == 65 and sorted(kept) == support["decoders"], "different retained clauses")
    broad, _ = hidden.closure(edges, refs, [hidden.STEP])
    narrow, _ = hidden.closure(edges, refs, [hidden.STEP], kept)
    graph = hidden.export_graph(sorted(names.values()), edges, refs, narrow, broad,
                                escaped | helpers, kept)
    check(graph == support["graph"], "different call or register graph")
    keys = graph["functions"]
    cuts, ordinary = [], []
    for fn, called in edges.items():
        for child in called - {fn}:
            group = cuts if hidden.gated(fn, child, kept) else ordinary
            group.append((keys[fn], keys[child], child))
    for name, pairs in (("ordinary", ordinary), ("gated", cuts)):
        pairs.sort()
        packed = hidden.chunks([src | dst << 16 for src, dst, _ in pairs], 32, 256)
        check(packed == graph[name], "decoder indices do not match packed graph")
    selected = [(i, child) for i, (_, _, child) in enumerate(ordinary) if child in kept]
    check(len(cuts) == 2750 and len(selected) == len(kept), "different dispatch partition")
    labels = [child for _, _, child in cuts]+[child for _, child in selected]
    check(len(labels) == len(set(labels)) and set(labels) == patterns.keys() | hidden.A32,
          "incomplete decoder projection")
    return [patterns.get(name) for name in labels], [i for i, _ in selected]


def columns(patterns):
    """Transpose 32 literal bit tests into bitsets of ordered edge indices."""
    check(len(patterns) == 2815, "wrong number of clauses")
    arm32 = [i for i, p in enumerate(patterns) if p is None]
    check(arm32 == [2747, 2748, 2749], "different mode dispatch")
    masks, values = [0]*32, [0]*32
    for i, row in enumerate(patterns):
        if row is None:
            continue
        mask, value, _ = row
        check(type(mask) is int and type(value) is int and 0 <= mask < 2**32 and
              value & mask == value, "invalid decoder test")
        for bit in range(32):
            masks[bit] |= ((mask >> bit) & 1) << i
            values[bit] |= ((value >> bit) & 1) << i
    return arm32, list(zip(masks, values, strict=True))


def render(patterns, selected):
    arm32, pairs = columns(patterns)
    check(len(selected) == 65 and sorted(set(selected)) == selected and
          all(type(i) is int and 0 <= i < 96909 for i in selected), "wrong retained edge indices")
    planes = ",\n   ".join(f"({hex(m)}, {hex(v)})" for m, v in pairs)
    text = (f"import HiddenClosure\n\nnamespace NiuePay.{MODULE}\n\n"
            f"def modeEdges : List Nat := {arm32}\n"
            f"def retainedEdges : List Nat := {selected}\n"
            f"def planes : List (Nat × Nat) :=\n  [{planes}]\n\n"
            f"end NiuePay.{MODULE}\n")
    return text.encode()


def source(snapshot, support):
    data = render(*rows(model(snapshot), support))
    check(digest(data) == DATA_SHA, "different C dispatch projection")
    return data


def proof_inputs(snapshot, support):
    sources = {MODULE: source(snapshot, support),
               "HiddenDispatch": (HERE/"HiddenDispatch.lean").read_bytes()}
    return sources, PRINTS.copy()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("snapshot", "support", "output"):
        parser.add_argument("--"+option, type=Path, required=True)
    args = parser.parse_args()
    report = json.loads(read(args.support, 3_000_000, "invalid hidden register report"))
    data = source(args.snapshot, report)
    with args.output.open("xb") as f:
        f.write(data)
    print(digest(data))
