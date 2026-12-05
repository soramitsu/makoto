"""Prove signed, single-branch direct receipts from the original source roots for their weighted rows."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile

import direct_closure as closure
import receipt_identity as identity
import recursive_domains as modules
import statement_syntax


def source_ports(graph):
    """Find individual signed roots that imply each row. Lean rechecks each use."""
    included = [i for i, keep in enumerate(graph["included"]) if keep][::-1]
    *roots, claim = graph["roots"]
    if claim[1] or not all(sign for _, sign in roots):
        raise ValueError("unexpected direct root polarity")
    result = {}

    def descend(node, sign, port):
        op, *args = graph["nodes"][node]
        if op == "atom":
            c, *ks = map(identity.dag.integer, args[0])
            row = (c, *ks) if sign else (-1 - c, *(-k for k in ks))
            result.setdefault(row, port)
        elif op == "not":
            descend(args[0], not sign, port)
        elif (op, sign) in (("and", True), ("or", False)):
            for child in args:
                descend(child, sign, port)

    for pos, (node, sign) in enumerate(roots):
        descend(node, sign, included[pos] if pos < len(included) else "length")
    descend(*claim, "claim")
    return result


def qualify_shape(graph, cert, family):
    if len(graph["branches"]) != 1:
        return None
    (matrix,) = graph["branches"]
    (weights,) = cert["weights"]
    if len(matrix) != len(weights):
        raise ValueError("row and weight counts differ")
    used = [w for w in weights if w]
    if len(used) < 2 or (family == "pair") != (used == [1, 1]):
        return None
    chosen = [tuple(map(identity.dag.integer, r)) for r, w in zip(matrix, weights) if w]
    ports = source_ports(graph)
    if any(r not in ports for r in chosen):
        return None
    return matrix, weights, [(r, ports[r]) for r in chosen]


def literal(values):
    return "[" + ",".join(map(str, values)) + "]"


def proof(index, raw, graph, data, ofuda, ob, shape, family):
    matrix, weights, chosen = shape
    name, binders, premises, _, printed, names = raw
    types = [(n, closure.carrier(t)) for n, (_, t) in zip(names, binders, strict=True)]
    variables = " ".join(f"({n} : {t})" for n, t in types)
    columns = [identity.dag.column_value(*types[j]) for j in graph["columns"]]
    coords = literal(columns)
    lines = printed.splitlines()[1:] if names else printed.splitlines()
    closure.require(len(lines) == len(premises) + 1, name)
    claim = lines[-1].strip()
    ports = []
    args = []
    labels = ("left", "right") if family == "pair" else [f"row{j}" for j in range(len(chosen))]
    for side, (row, port) in zip(labels, chosen, strict=True):
        witness = []
        premise = ""
        if port == "claim":
            premise = f"(h : ¬ ({claim}))"
            witness = ["denied"]
        elif port != "length":
            line = lines[port].strip()
            prefix = f"(h{port+1} : "
            closure.require(line.startswith(prefix) and line.endswith(") →"), name)
            premise = "(h : " + line[len(prefix):-3] + ")"
            witness = [f"h{port+1}"]
        # Compare a sparse mathematical expression to the full signed row in
        # the checker. The second proof is against this one original premise.
        expr = closure.row_expr(row, columns)
        tactics = "first | assumption | omega"
        if "Makoto.Seq.update" in premise:
            tactics += " | (subst_vars <;> simp only [Makoto.Seq.len_update] <;> omega)"
        tactics += " | (simp_all [Makoto.Seq.len] <;> omega) | grind"
        ports.append(f"""private theorem {side}Port {variables} {premise} :
    0 ≤ DirectPairReceipt.value {literal(row)} {coords} := by
  classical
  have fact : {expr} := by
    {tactics}
  simpa only [DirectPairReceipt.value, DirectPairReceipt.dot, List.headD_cons, List.tail_cons, Int.zero_mul, Int.one_mul,
    Int.zero_add, Int.add_zero, Int.add_assoc] using fact""")
        args.append("(" + " ".join([side + "Port", *names, *witness]) + ")")
    intro = " ".join([*names, *(f"h{j+1}" for j in range(len(premises)))])
    digest = closure.signed.mixed.digest
    if family == "pair":
        left, right = [literal(r) for r, _ in chosen]
        name_space = f"Pair{index}"
        accepted = f"""theorem accepted : readPair e bytes m = some ({left},{right}) :=
  verified _ _ _ ws _ _ rfl rfl packed (by decide) (by decide)"""
        conclusion = f"exact checked _ _ _ _ _ accepted {coords} {args[0]} {args[1]}"
    else:
        name_space = f"Weighted{index}"
        width = len(columns)
        selected = literal(f"({multiplier},{literal(row)})"
                           for multiplier, (row, _) in zip((w for w in weights if w), chosen, strict=True))
        accepted = f"""private def selected : DirectWeightedReceipt.Selected := {selected}
theorem accepted : DirectWeightedReceipt.readWeighted e bytes {width} m = some selected :=
  DirectWeightedReceipt.verified _ _ _ _ ws selected rfl rfl packed (by decide) (by decide) (by decide)"""
        branches = " | ".join("rfl" for _ in chosen)
        steps = "\n".join(f"  · exact {arg}" for arg in args)
        conclusion = f"""apply DirectWeightedReceipt.checked _ _ _ _ _ accepted {coords} rfl
  intro p member
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with {branches}
{steps}"""
    return f"""namespace {name_space}
private def e : Expected := ⟨EvidenceSource.profile,{digest(ofuda['base'])},{json.dumps(name)},{digest(ob['goal'])}⟩
private def m : Matrix := {literal(literal(r) for r in matrix)}
private def bytes : Bytes := {literal(data)}
private def ws : Weights := {literal(weights)}
private theorem packed : EvidenceWire.canonical (direct e ws) = some bytes := by decide +kernel
{accepted}
{chr(10).join(ports)}
theorem printed : {printed} := by
  classical
  {('intro ' + intro) if intro else 'skip'}
  apply Classical.byContradiction
  intro denied
  {conclusion}
run_cmd checkNativeProofAxioms `{name_space}.accepted
run_cmd checkNativeProofAxioms `{name_space}.printed
end {name_space}
"""


HEADER = """import audit.NativeProof.DirectPairReceipt
import audit.NativeProof.Axioms
import SignedDefs
open NativeProof EvidenceReplay DirectPairReceipt
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
"""


def audit(raw, graphs, archive, work, lean_dir, env, family):
    manifest = json.loads(archive.read_bytes())
    objects = archive.with_suffix(".evidence")
    inventory = []
    bodies = []
    for ob, goal in zip(manifest["obligations"], raw["goals"], strict=True):
        name = goal[0]
        data = (objects / identity.file_key(ob["evidence"])).read_bytes()
        cert = json.loads(data)
        if cert["translation"] != "direct":
            continue
        record = graphs.pop(name)
        closure.require(record["evidence"] == ob["evidence"] and ob["id"] == name, name)
        graph = record["graph"]
        shape = qualify_shape(graph, cert, family)
        if shape is None:
            continue
        bodies.append(proof(len(bodies), goal, graph, data, manifest, ob, shape, family))
        inventory.append(name)
    closure.require(not graphs and inventory, "incomplete direct observer output or no qualifying branches")
    modules.run_module(lean_dir, env, work, "SignedDefs", raw["definitions"], library=True)
    header = HEADER if family == "pair" else "import audit.NativeProof.DirectWeightedReceipt\n" + HEADER
    prefix = "Pair" if family == "pair" else "Weighted"
    def compile_batch(start):
        modules.run_module(lean_dir, env, work, f"{prefix}Batch{start}",
                           header + "\n".join(bodies[start:start + 8]))
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_batch, range(0, len(bodies), 8)))
    return inventory


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--shape", choices=("pair", "sum"), default="pair",
                     help="select two unit multipliers, or other weighted sums with at least two nonzero entries")
    cli.add_argument("--package", type=Path, required=True)
    cli.add_argument("--archive", type=Path, required=True)
    cli.add_argument("--harness", type=Path, required=True, help="compiled Kamotsu library-test observer")
    cli.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL / ".lake/build/lib/lean")
    cli.add_argument("--inventory", type=Path, help="write the verified obligation IDs")
    args = cli.parse_args()
    archive = args.archive.resolve(strict=True)
    lean_path = args.lean_path.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-direct-pairs-") as tmp:
        work = Path(tmp).resolve()
        paths = dict(os.environ, MAKOTO_AUDIT_ARCHIVE=str(archive),
                     MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)))
        for test, file in ((statement_syntax.OBSERVER, "syntax"), (closure.OBS, "graphs")):
            subprocess.run([args.harness.resolve(strict=True), "--exact", test, "--ignored"],
                           cwd=work, env=dict(paths, MAKOTO_AUDIT_TRACE=str(work / file)), check=True)
        raw = json.loads((work / "syntax").read_bytes())
        records = [json.loads(line) for line in (work / "graphs").read_text().splitlines()]
        graphs = {r["id"]: r for r in records}
        closure.require(len(graphs) == len(records), "duplicate observed direct receipt")
        statement_syntax.audit(raw, archive, lean_path, work)
        lean = Path(subprocess.check_output(["lake", "env", "which", "lean"],
                                            cwd=identity.dag.FORMAL, text=True).strip())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, lean_path,
                                                  identity.dag.FORMAL / ".lake/build/lib/lean"))))
        ids = audit(raw, graphs, archive, work, lean.parent, env, args.shape)
        if args.inventory:
            args.inventory.write_text(json.dumps(ids, indent=2) + "\n")
        print(f"Checked the original statement and exact {args.shape} receipt for {len(ids)} direct obligations.")


if __name__ == "__main__":
    main()
