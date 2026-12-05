"""Cross-check both RUP checkers on accepted proofs and adversarial refutations."""

from pathlib import Path
import subprocess
import tempfile

from core_lrat import compiled_checker, reference_replay


def main():
    cases = [
        ("p cnf 2 3\n1 2 0\n-1 0\n-2 0\n", "4 2 0 2 1 0\n4 d 2 0\n5 0 3 4 0\n", True),
        ("p cnf 2 3\n1 2 0\n-1 0\n-2 0\n", "4 2 0 2 1 0\n4 d 4 0\n5 0 3 4 0\n", False),
        ("p cnf 2 1\n1 2 0\n", "2 0 1 0\n", False),
        ("p cnf 1 2\n1 0\n-1 0\n", "3 0 1 -2 0\n", False),
        ("p cnf 1 2\n1 1 0\n-1 0\n", "3 0 1 2 0\n", True),
        ("p cnf 1 2\n1 0\n-1 0\n", "2 0 1 2 0\n", False),
        ("p cnf 1 1\n1 0\n", "2 1 -1 0 0\n", False),
        ("p cnf 2 1\n0\n", "", True),
        ("p cnf 1 1\n2 0\n", "2 0 1 0\n", False),
        ("p cnf 1 2\n1 0\n", "", False),
        ("p cnf 1 2\n1 0\n-1 0\n", "3 0 0\n", False),
    ]
    with tempfile.TemporaryDirectory(prefix="norito-rup-tests-") as scratch:
        folder = Path(scratch)
        cnf, proof = folder / "problem.cnf", folder / "proof.lrat"
        for i, (source, certificate, expected) in enumerate(cases):
            cnf.write_text(source)
            proof.write_text(certificate)
            try:
                reference_replay(cnf, proof)
                slow = True
            except ValueError:
                slow = False
            native = subprocess.run([compiled_checker()[1], cnf, proof], capture_output=True)
            if slow != expected or (native.returncode == 0) != expected:
                raise ValueError(f"RUP checker disagreement for case {i}")
    print(f"Both checkers passed {len(cases)} acceptance and rejection cases.")


if __name__ == "__main__":
    main()
