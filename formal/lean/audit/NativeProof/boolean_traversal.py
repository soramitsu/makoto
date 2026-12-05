"""Compare the production term traversal's complete graphs with the proved Lean traversal."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from norito_radix import compile_adapter

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
BINARY = {"and": ("And", "conj"), "or": ("Or", "disj"), "iff": ("Iff", "equiv")}
CASES = [
    True, False, 0, 1, 2, ("not", 0), ("not", ("not", 2)),
    ("and", ("not", 0), ("not", 1)),
    ("or", ("and", 1, 2), ("and", 2, 1)),
    ("iff", False, 2),
    ("and", ("or", 0, 1), ("or", 0, 1)),
    ("or", 1, ("not", 1)),
    ("iff", ("and", 0, 2), ("or", 1, 2)),
    ("imp", 0, 1),
    ("imp", ("and", 1, 0), ("not", 2)),
    ("imp", ("imp", 0, 1), ("imp", 1, 2)),
]
MUTATIONS = {
    "right_first": ("let a = self.term(left, child)?;\n                let b = self.term(right, child)?;",
                    "let b = self.term(right, child)?;\n                let a = self.term(left, child)?;"),
    "repeat_left": ("let b = self.term(right, child)?;", "let _ = right; let b = self.term(left, child)?;"),
    "disjunction": ("Op::Or => Formula::Or(a, b),", "Op::Or => Formula::And(a, b),"),
    "negation": ("Ok(Value::Prop(self.insert(Formula::Not(id))))", "Ok(Value::Prop(id))"),
    "wrong_antecedent": ("Op::Imp => Formula::Or(self.insert(Formula::Not(a)), b),",
                         "Op::Imp => Formula::Or(self.insert(Formula::Not(b)), a),"),
    "early_implication": (
        "let a = self.term(left, child)?;",
        """let a = self.term(left, child)?;
                if *op == Op::Imp {
                    let lhs = self.insert(Formula::Not(a.prop()?));
                    let rhs = self.term(right, child)?.prop()?;
                    return Ok(Value::Prop(self.insert(Formula::Or(lhs, rhs))));
                }""",
    ),
}


def terms(tree):
    if isinstance(tree, bool):
        return ("Term::True" if tree else "Term::False", f"(.literal {str(tree).lower()})")
    if isinstance(tree, int):
        return f"v[{tree}].var()", f"(.atom {tree})"
    op, left, *rest = tree
    rust, lean = terms(left)
    if op == "not":
        return f"not({rust})", f"(.neg {lean})"
    other, right = terms(rest[0])
    if op == "imp":
        return f"infix(Op::Imp, {rust}, {other})", f"(.imp {lean} {right})"
    rust_op, lean_op = BINARY[op]
    return f"infix(Op::{rust_op}, {rust}, {other})", f"(.binary .{lean_op} {lean} {right})"


def snapshots(folder, mutations):
    # Only the private term lowerer needs to be copied into the observer.
    # All Ukehi terms and binder identities come from the real library.
    source = LOWER.read_text().split("fn directions(", 1)[0].replace("//!", "//")
    bodies = {"original": source}
    if mutations:
        for name, (old, new) in MUTATIONS.items():
            if source.count(old) != 1:
                raise ValueError(f"expected one production mutation site for {name}")
            bodies[name] = source.replace(old, new)
    probe = (HERE / "boolean_traversal.rs").read_text()
    rust = ["#![allow(dead_code, unused_imports)]", "use ukehi::term::{Op, Term, infix, not};"]
    calls = []
    for name, body in bodies.items():
        rust.append(f"mod {name} {{\n{body}\n{probe}\n}}")
        for case in CASES:
            expr, _ = terms(case)
            arg = "v" if "v[" in expr else "_"
            calls.append(f'println!("{{}}", {name}::observe(|{arg}| {expr}));')
    file = folder / "main.rs"
    file.write_text("\n".join([*rust, "fn main() {", *calls, "}"]))
    binary = compile_adapter(folder, file, "boolean-traversal")
    lines = subprocess.check_output([binary], text=True).splitlines()
    if len(lines) != len(bodies) * len(CASES):
        raise ValueError("incomplete graph snapshots")
    return {name: [json.loads(line) for line in lines[i:i + len(CASES)]]
            for name, i in zip(bodies, range(0, len(lines), len(CASES)))}


def lean_node(node):
    kind, *args = node
    if kind == "literal":
        return f".literal {str(args[0]).lower()}"
    if kind == "atom":
        return f".atom {args[0]}"
    if kind == "neg":
        return f".neg {args[0]}"
    if kind in {"conj", "disj", "equiv"}:
        return f".binary .{kind} {args[0]} {args[1]}"
    raise ValueError(f"unexpected production node {node}")


def check(folder, graphs):
    unit = [
        "import audit.NativeProof.BooleanTraversal", "open NativeProof",
        "open ScalarNodes ScalarConstruction StructuralIntern",
        "def seed : Arena (List Int) := [[0,1,0,0], [0,0,1,0], [0,0,0,1]].foldl "
        "(fun g row => (insert g (.atom row)).1) (empty _)",
        "def observed (t : BooleanTraversal.Expr) := (BooleanTraversal.lower seed t).map "
        "(fun (g,i) => (g.nodes,i))",
    ]
    for name, group in graphs.items():
        controls = 0
        for i, (nodes, root) in enumerate(group):
            if name != "original" and group[i] == graphs["original"][i]:
                continue
            _, term = terms(CASES[i])
            graph = ", ".join(map(lean_node, nodes))
            relation = "=" if name == "original" else "≠"
            unit.append(f"theorem {name}_{i} : observed {term} {relation} some ([{graph}], {root}) := by decide")
            controls += 1
        if not controls:
            raise ValueError(f"production change {name} retained all node and root IDs")
    file = folder / "Observed.lean"
    file.write_text("\n".join(unit) + "\n")
    library_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True
    ).strip()
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(folder), library_path])}
    for command in (["lean", "-DwarningAsError=true", "-o", "Observed.olean", file.name],
                    ["leanchecker", "Observed"]):
        tool = subprocess.check_output(["lake", "env", "which", command[0]], cwd=FORMAL, text=True).strip()
        subprocess.run([tool, *command[1:]], cwd=folder, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-boolean-traversal-") as directory:
        work = Path(directory)
        graphs = snapshots(work, options.mutations)
        check(work, graphs)
    print(f"Lean matched {len(CASES)} production Boolean graphs and distinguished {len(graphs) - 1} mutations.")
