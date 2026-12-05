"""Compare two direct receipt shapes with the compiled Rust fallback and projection."""
import os
from pathlib import Path
import subprocess
import tempfile

import prefix_source
import recursive_domains


def main():
    source = prefix_source.LOWER.read_text()
    differences = prefix_source.DIFFERENCE.read_text()

    def observe(text):
        runs = prefix_source.runtime(text, differences)
        # The prefix harness projects a stored row through a nonidentity
        # column order, then projects an empty expansion with those same columns.
        projected, sentinel = runs[6:8]
        return projected, sentinel

    projected, fallback = observe(source)
    sign = prefix_source.one(source, "branches.push(vec![ctx.constant(-1)])",
                             "branches.push(vec![ctx.constant(1)])")
    reversed_columns = prefix_source.one(source, ".chain(ctx.columns.values().map(|(c, _)| *c))",
                                         ".chain(ctx.columns.values().rev().map(|(c, _)| *c))")
    _, wrong_constant = observe(sign)
    wrong_order, _ = observe(reversed_columns)

    def branch(rows):
        (matrix,) = rows
        return str(matrix)

    # Apply the released unit weight to each compiled fallback. For the
    # nonconstant row keep the other row and every multiplier fixed while
    # changing only the Rust order of retained source columns.
    def paired(rows):
        ((row,),) = rows
        return [row, [17, 0, 0], [-6, 3, -2]]

    code = f"""import audit.NativeProof.DirectClosureReceipt
import audit.NativeProof.DirectPairReceipt
open NativeProof DirectClosureReceipt DirectPairReceipt
example : fallbackWitness 2 {branch(fallback)} [1] = true := by decide
example : fallbackWitness 2 {branch(wrong_constant)} [1] = false := by decide
private def pairOK (matrix : EvidenceReplay.Matrix) (ws : EvidenceReplay.Weights) : Bool :=
  match pick matrix ws with
  | some (a,b) => conflict a b
  | none => false
example : pairOK {paired(projected)} [1,0,1] = true := by decide
example : pairOK {paired(wrong_order)} [1,0,1] = false := by decide
example : pairOK {paired(projected)} [0,1,1] = false := by decide
example : pairOK {paired(projected)} [1,1] = false := by decide
"""
    lean = Path(subprocess.check_output(["lake", "env", "which", "lean"],
                                        cwd=prefix_source.HERE.parents[1], text=True).strip())
    with tempfile.TemporaryDirectory(prefix="makoto-direct-receipt-control-") as tmp:
        lib = prefix_source.HERE.parents[1] / ".lake/build/lib/lean"
        search = [tmp, *os.environ.get("LEAN_PATH", "").split(os.pathsep), str(lib)]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(p for p in search if p))
        recursive_domains.run_module(lean.parent, env, Path(tmp), "DirectControl", code)
    print("Checked the production fallback and signed column order. Reversing the Rust fallback sign "
          "or column order and moving or truncating the multipliers failed the corresponding checks.")


if __name__ == "__main__":
    main()
