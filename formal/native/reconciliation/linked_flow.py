"""Produce proof terms for the PC-indexed Lean fetch relation.

The graph builder only suggests a decomposition. Every scalar literal,
branch edge, fallthrough, vector span and cut point is checked against
the actual byte image by LinkedFlow.lean, including both branch arms.
"""
from pathlib import Path
import re

if __package__:
    from . import adaptive_caller, linked_macho, residual_physical as physical
else:
    import adaptive_caller
    import linked_macho
    import residual_physical as physical

HERE = Path(__file__).resolve().parent
NS = "A64.Residual.Fetch"
PRINTS = {
    "LinkedFlow": (NS, "instruction vectorWords vectorResult"),
    "LinkedFlowProof": (NS, "entry checked regular mixed"),
    "LinkedExecution": (NS, "unique only callEq linked"),
    "LinkedDriver": (NS, "same million"),
    "LinkedClosureReader": (NS, ""),
    "LinkedClosure": (NS, "endpoints plan terminal closure"),
    "LinkedResult": ("A64.Residual.Transfer", "decoded read output"),
    "LinkedReturn": ("A64.Residual.Transfer", "saved preserved restore"),
    "LinkedStart": ("A64.Residual.Transfer", "span initialized measured"),
    "LinkedGuard": ("A64.Residual.Guard", "registers pass measured closure rejection"),
    "LinkedAdapter": ("A64.Residual.Adapter",
                      "pointwise footprint measured stackWord fields outsideFrame savedWords preserved"),
    "LinkedAdapterView": ("A64.Residual.Adapter", "setup kept prepared"),
    "LinkedAdapterChain": ("A64.Residual.Adapter", "branch handoffAt preparedAt framed"),
    "LinkedExit": (NS + ".AdapterExit", "branch reduction restore witness callee linkedExit"),
    "LinkedHandoff": ("A64.Residual.Adapter", "exitAt"),
    "LinkedMemory": ("A64.Residual.Adapter", "stable refreshed carries stepAt"),
    "LinkedSeries": ("A64.Residual.Adapter", "traverse"),
    "LinkedService": ("A64.Residual.Transfer", "layout frames returned endToEnd"),
    "LinkedAssertion": ("A64.Residual.Assertion", "sites decoded branch mapped"),
    "LinkedAssertionBytes": ("A64.Residual.Assertion", "reaches unchanged arguments ledger"),
    "LinkedAssertionService": ("A64.Residual.Assertion", "stopped refusal"),
    "LinkedAssertionControls": ("A64.Residual.Assertion.Controls", "checks control mutations"),
}


def proof(words):
    blocks = [int(x) for x in re.findall(rb"^def at(\d+) ", physical.graph(words), re.M)]
    lines = ["import LinkedFlow", "namespace NiuePay." + NS, "open Publication",
             "set_option maxRecDepth 32768", "set_option maxHeartbeats 8000000"]
    roots = {0: "entry", **physical.CUTS}

    def edge(pc):
        if pc in physical.CUTS:
            return f"(Flow.stop {pc} .{physical.CUTS[pc]} rfl)"
        if pc in blocks:
            return f"block{pc}"
        return term(pc)

    def term(pc):
        if pc == 171:
            return f"(Flow.vector vectorWords {edge(749)})"
        if pc == 988:
            return "(Flow.done rfl)"
        word = words[pc]
        args = f"{'true' if pc in roots else 'false'} {pc} {word:#x}"
        dst = physical.target(pc, word)
        if dst is None:
            return f"(Flow.linear {args} rfl\n    {edge(pc+1)})"
        if word >> 26 == 5:
            return f"(Flow.goto {args} {dst} rfl {edge(dst)})"
        return f"(Flow.branch {args} {dst} rfl {edge(dst)} {edge(pc+1)})"

    for pc in blocks:
        header = "theorem " + roots[pc] if pc in roots else f"private theorem block{pc}"
        start = "true" if pc in roots else "false"
        lines.extend(["", f"{header} : Flow {start} {pc} at{pc} :=", "  " + term(pc)])
    lines.extend("#print axioms " + name for name in roots.values())
    lines.append("end NiuePay." + NS)
    return ("\n".join(lines) + "\n").encode()


def reader(image, words):
    # Reuse the independent caller decoder in an isolated namespace. Its
    # adapter literals come from this image. The closure words are passed
    # to the decoder from Mach.batch's parent image in LinkedClosure.
    info = linked_macho.report(image, words)
    data = image.read_bytes()
    def code(name, count):
        start = info[name] - linked_macho.BASE
        return data[start:start + count*4]
    current = adaptive_caller.Caller(info["first"], info["adapter"], info["batch"], info["panic"],
                                     code("first", 281), code("adapter", 77))
    return adaptive_caller.lean_source({adaptive_caller.AFTER: current}, reader_only=True)


def modules(words, image):
    generated = {"LinkedFlowProof": proof(words), "LinkedClosureReader": reader(image, words)}
    return {k: generated[k] if k in generated else (HERE / (k + ".lean")).read_bytes()
            for k in PRINTS}
