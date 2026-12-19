"""Lift the pinned physical graph to record its actual ledger stores.

Branch continuations in the original graph return Option Stop. Generalize
only that return type, then check specialization against Physical.jump by
definitional equality in Lean. Every word, PC, target, continuation and
cut comes from the same physical projection.
"""
from pathlib import Path

if __package__:
    from . import residual_physical as physical
else:
    import residual_physical as physical

HERE = Path(__file__).resolve().parent
NS = "A64.Residual.Publication"
PRINTS = {
    "ResidualPublicationJump": (NS, "original"),
    "ResidualPublication": (NS, "stepProjection single pair"),
    "ResidualPublicationCode": (NS, ""),
    "ResidualPublicationEntry": (NS, "entryTrace"),
    "ResidualPublicationRows": (NS, "regularTrace mixedTrace checkedTrace"),
    "ResidualPublicationWalk": (NS, "rowTrace trace runTrace"),
    "ResidualPublicationCall": (NS, "executeEq callEq linked one linkedChunks"),
}


def branch():
    source = (HERE / "ResidualPhysicalStep.lean").read_text()
    start = source.index("def jump (ctx")
    end = source.index("end NiuePay.A64.Residual.Physical", start)
    body = source[start:end].replace("def jump (ctx", "def choose {α : Type} (ctx")
    body = body.replace("(yes no : Next) : Option Stop", "(yes no : CPU → Option α) : Option α")
    return (f"""import ResidualChain
namespace NiuePay.{NS}
open NiuePay.Batch Adaptive Physical
set_option autoImplicit false
{body}
theorem original : @choose Stop = Physical.jump := by rfl

#print axioms original
end NiuePay.{NS}
""").encode()


def graph(words):
    source = physical.graph(words).decode()
    return (source.replace("import ResidualPhysicalStep", "import ResidualPublication")
            .replace("NiuePay." + physical.NS, "NiuePay." + NS)
            .replace("(ctx : Context) (s : CPU) : Option Stop",
                     "(ctx : Physical.Context) (s : LogState) : Stores.Result")
            .encode())


def modules(words):
    generated = {"ResidualPublicationJump": branch(), "ResidualPublicationCode": graph(words)}
    return {name: generated[name] if name in generated else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}
