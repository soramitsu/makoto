"""Check repeated non-tail calls and mutations to their continuations."""
import sys

import borrow_chain as chain

PINS = {
    "Series": "7c9918f30eb72087673ee52eea94ffc91b4e45933cdf562a59ad9db93651708b",
    "Late": "4f6ace02d5e2ae31777c3708299b53856c93114c163f31bdd8f27ced89aca20d",
}
INVENTORIES = {
    "Series": "284641b7d7ffe4e9417b15d9a08e4f1781466edb9dd5aa65d3f4b56351b40ce7",
    "Late": "53bfab3e071ae259f238562ec29fb9d8ec209b93270aadca13fcb96a3f2c9ac6",
}


def cases():
    [source] = [src for name, src, *_ in chain.cases() if name == "Dispatch"]
    first = (chain.HERE/"dispatch.mkt.inc").read_bytes().split(b"\n\n")[0]+b"\n"
    relay = (chain.HERE/"series.mkt.inc").read_bytes()
    body = chain.nested.change(source, first, relay)
    yield "Series", body, "series 1", 16, []
    late = chain.nested.change(body, b"right.bytes[1]", b"right.bytes[6]")
    yield "Late", late, "series 6", 16, ["main::relay#s7.bounds.1"]


def generate(inputs):
    code = ["""import BorrowSequenceDemo
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""]
    for name, _, model, _, _ in cases():
        code.append(chain.observed(name, inputs[name][0], model, PINS))
    code.append("end Makoto.S1.Loans.Nested.Borrow.Sequence.Demo\n")
    return {"BorrowSequenceObserved": "\n".join(code)}


MODULES = [name for name in chain.MODULES if not name.endswith(("Observed", "Links"))] + [
    "BorrowSequence"+suffix for suffix in ("", "WP", "Core", "Demo", "Observed", "Links")]
GENERAL = """
ordinary Steps.walked Final.replay Final.unique walkMore simulateMore Final.exact
link prepared predicted wpCall wpBlock allGoals conclude entire reject fromBytes rejectBytes
""".split()
EXAMPLES = """
reheader relayInputs leaf cons validRelay covered initiated output noLateWrite
Series.received Late.received seriesLink lateLink
""".split()
NAMES = ["Loans.Nested.Borrow.Sequence."+key for key in GENERAL+["Demo."+name for name in EXAMPLES]]


if __name__ == "__main__":
    chain.main(sys.modules[__name__])
