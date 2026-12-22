"""Check trace transfer, bounded contexts and divergence at the helper interface."""
import argparse
from pathlib import Path

from operand_proofs import seal

HERE = Path(__file__).resolve().parent
PIN = "f34a0abd1e18fb356250cd5bb88e4d6ab1f623060ba1d76d69075e55f17a9c27"
IMPORTS = """import ConcreteContexts
open NiuePay.ConcreteContexts NiuePay.ConcreteInteraction"""
BODY = "(fun n : Nat => Sum.inr (n,id) : Body Nat Nat Nat Nat)"
STOP = "(fun n : Nat => Sum.inl n : Body Nat Nat Nat Nat)"
CONTROLS = [
    f"(probe {BODY} tape 0 2 [9]).events.length = 1",
    f"(probe {BODY} tape 1 2 [9]).boundary = .inr 2",
    f"(probe {BODY} tape 1 2 []).events.length = 1",
    f"replay {STOP} 2 [(2,9)] = some 2",
    f"replay {STOP} 2 [] = some 3",
    f"replay {BODY} 2 [] = some 2",
    f"replay {BODY} 2 [(3,9)] = some 9",
    f"(probe {BODY} tape 2 2 [9,8,7]).world = [9]",
]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    a = p.parse_args()
    files = {k:(HERE/(k+".lean")).read_text() for k in ("ConcreteInteraction","ConcreteContexts")}
    seal(a,PIN,files,{},{"interface":"stateful helper calls"},IMPORTS,CONTROLS)


if __name__=="__main__":
    main()

