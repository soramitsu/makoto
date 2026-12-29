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

if __package__:
    from . import vector_hidden as hidden
else:
    import vector_hidden as hidden

HERE = Path(__file__).resolve().parent
check, read = hidden.check, hidden.read_regular
MODULE = "HiddenDispatchData"
CHECKER = "reconciliation/dispatch_planes"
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
    """Bind generated goto labels and calls to the same ARM32 gate as the graph."""
    targets = json.loads(hidden.run_checker(CHECKER, ["modes"], [body.encode()]))
    check(set(targets) == hidden.A32, "inconsistent A32 gate")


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
    """Decode native little-endian columns for independent row comparisons."""
    planes = hidden.run_checker(CHECKER, ["columns"], [hidden.encoded(patterns)])
    fields = (int.from_bytes(planes[i:i+352], "little") for i in range(0, len(planes), 352))
    return [2747, 2748, 2749], list(zip(fields, fields, strict=True))


def render(patterns, selected):
    return hidden.run_checker(CHECKER, ["render"], [hidden.encoded(patterns), hidden.encoded(selected)])


def source(snapshot, support):
    patterns, selected = rows(model(snapshot), support)
    return hidden.run_checker(CHECKER, ["source"], [hidden.encoded(patterns), hidden.encoded(selected)])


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
