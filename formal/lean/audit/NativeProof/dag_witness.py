"""Independently replay a native certificate's actual lowering DAGs and original Ukehi goal."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import core_witness as core

FORMAL = core.FORMAL
ROOT = core.ROOT
TEST = "native_proof::audit::export"
HEADER = """import audit.NativeProof.Axioms
import audit.NativeProof.MatrixDriver
open NativeProof NativeProof.CoreExec NativeProof.Limbs
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""


def integer(i):
    if str(int(i)) != str(i):
        raise ValueError("noncanonical integer in lowering trace")
    return int(i)


def arr(xs):
    return "[" + ", ".join(xs) + "]"


def linear(row, xs):
    c, *coeff = map(integer, row)
    rest = "(0 : Int)"
    for k, x in reversed(list(zip(coeff, xs, strict=True))):
        rest = f"(({k} : Int)*({x}) + {rest})"
    return f"(({c} : Int) + {rest})"


def both(xs):
    return " ∧ ".join(f"({x})" for x in xs) if xs else "True"


def either(xs):
    return " ∨ ".join(f"({x})" for x in xs) if xs else "False"


def invoke(name, args):
    return "(" + " ".join([name] + [f"({x})" for x in args]) + ")"


def accepted(i, rows, weights, call, ids):
    """Derive contradiction for the actual list of signed rows at all assignments."""
    expected, _ = core.matrix(rows, weights)
    if call != expected:
        raise ValueError(
            "observed interpreter arguments differ from signed rows and certificate weights"
        )
    count = len(rows[0]) - 1
    xs = [f"v{k}" for k in range(count)]
    variables = " ".join(f"({x} : Int)" for x in xs)
    if not any(weights):
        raise ValueError("matrix witness has no nonzero entry")
    props = [f"0 ≤ {linear(r, xs)}" for r in rows]
    raw = arr(arr(str(k) for k in row) for row in rows)
    wire = arr(map(str, call["cells"]))
    chosen = arr(map(str, call["weights"]))
    cols = count+1
    branches = " | ".join("rfl" for _ in rows)
    head = f"""
private def rows{i} : List (List HostMatrixSource.Coeff) := {raw}
private def weights{i} : List HostMatrixSource.Weight := {arr(map(str,weights))}
private theorem capture{i} : HostMatrixSource.build rows{i} weights{i} = .invoke {wire} {chosen} {cols} := by decide +kernel
private theorem coreAccepted{i} : {core.matrix_observation(call, ids)} = some (.flag true,none) := by decide +kernel
private theorem accepted{i} : RuntimeVerdict.defaultCheck actualTyped {ids['contradiction']} rows{i} weights{i} = some true := by
  unfold RuntimeVerdict.defaultCheck RuntimeVerdict.check
  rw [capture{i}]
  decide +kernel
theorem reject{i} {variables} : ¬({both(props)}) := by
  intro satisfied
  have width : ∀ r ∈ rows{i}, r.length = ({arr(xs)} : List Int).length+1 := by
    intro r member
    simp only [rows{i},List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with {branches} <;> rfl
  apply defaultInvocation rows{i} weights{i} {arr(xs)} width accepted{i}
  intro r member
  simp only [rows{i},List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with {branches}
"""
    proofs = []
    for k in range(len(rows)):
        proj = "satisfied" + ".2" * k + (".1" if k < len(rows)-1 else "")
        proofs.append(f"  · change {props[k]}\n    exact {proj}")
    return head + "\n".join(proofs) + f"\nrun_cmd checkNativeProofAxioms `reject{i}\n"


def prepared(trace):
    name_re = re.compile(r"[A-Za-z_][A-Za-z_0-9']*\Z")
    for dag in trace["dags"]:
        binds = dag["goal"]["binders"]
        if any(not name_re.fullmatch(n) for n, _ in binds):
            raise ValueError("unrecognized emitted binder name")
        if len(dag["columns"]) != len(set(dag["columns"])) or dag["columns"] != sorted(
            dag["columns"]
        ):
            raise ValueError("ambiguous native column order")
        for col in dag["columns"]:
            if not 0 <= col < len(binds):
                raise ValueError("unbound integer column")
    if trace["statement"] != trace["goal"]["statement"]:
        raise ValueError("regenerated goal disagrees with Ukehi's digest-bound statement")


def column_value(name, ty):
    if ty == "Int":
        return name
    if ty == "Bool":
        return f"(if {name} then (0 : Int) else -1)"
    if ty == "Prop":
        return f"(@ite Int {name} (Classical.propDecidable _) 0 (-1))"
    if ty.startswith("List "):
        return f"(Makoto.Seq.len {name})"
    raise ValueError(f"uninterpreted source column {ty}")


def gate_proof(dag, index, branch_ids):
    goal = dag["goal"]
    binds = goal["binders"]
    binder_args = [name for name, _ in binds]
    variables = " ".join(f"({name} : {ty})" for name, ty in binds)
    source_xs = [column_value(*binds[i]) for i in dag["columns"]]
    atoms, exprs = {}, []
    for i, (op, *args) in enumerate(dag["nodes"]):
        if op == "atom":
            row = tuple(map(integer, args[0]))
            if len(row) != len(source_xs) + 1:
                raise ValueError("atom arity mismatch")
            if row in atoms:
                raise ValueError("duplicate normalized atom")
            atoms[row] = f"a{i}"
            expr = f"a{i}"
        elif op == "constant":
            expr = "True" if args[0] is True else "False" if args[0] is False else None
        elif op in ("not", "and", "or", "iff"):
            if len(args) != (1 if op == "not" else 2) or any(
                type(k) is not int or not 0 <= k < i for k in args
            ):
                raise ValueError("invalid lowering DAG edge")
            expr = (
                f"(¬ {exprs[args[0]]})"
                if op == "not"
                else f"({exprs[args[0]]} "
                + {"and": "∧", "or": "∨", "iff": "↔"}[op]
                + f" {exprs[args[1]]})"
            )
        else:
            raise ValueError("unsupported gate")
        if expr is None or len(expr) > 100000:
            raise ValueError("invalid or oversized DAG")
        exprs.append(expr)
    roots = dag["roots"]
    if not roots or roots[-1][1] is not False:
        raise ValueError("missing negated claim")

    def signed(expr, b):
        return expr if b else f"(¬{expr})"

    requirements = [signed(exprs[i], b) for i, b in roots]

    def signed_atom(row):
        row = tuple(map(integer, row))
        if row in atoms:
            return atoms[row]
        opposite = (-1 - row[0],) + tuple(-k for k in row[1:])
        if opposite in atoms:
            return f"(¬ {atoms[opposite]})"
        if not any(row[1:]):
            return "True" if row[0] >= 0 else "False"
        raise ValueError("emitted row is not a signed DAG atom")

    paths = [both([signed_atom(r) for r in b]) for b in dag["branches"]]
    atoms_binders = " ".join(f"({v} : Prop)" for v in atoms.values())
    coverage = f"theorem cover{index} {atoms_binders} : ({both(requirements)}) → ({either(paths)}) := by\n  classical\n  grind\n"

    def source_expr(text, xs):
        for row, a in atoms.items():
            text = re.sub(r"\b" + a + r"\b", f"(0 ≤ {linear(row, xs)})", text)
        return text

    included = [i for i, take in enumerate(dag["included"]) if take]
    sources = [goal["hyps"][i] for i in reversed(included)]
    source_positions = [f"h{i + 1}" for i in reversed(included)]
    while len(sources) < len(roots) - 1:
        sources.append("True")
        source_positions.append("True.intro")
    sources.append(f"¬ ({goal['claim']})")
    source_positions.append("noClaim")
    bool_cases = [
        f"cases {v}" if ty == "Bool" else f"by_cases flag{k} : {v}"
        for k, (v, ty) in enumerate(binds)
        if ty in ("Prop", "Bool")
    ]
    fallback = ""
    if 0 < len(bool_cases) <= 4:
        fallback = " | (" + " <;> ".join(bool_cases + ["simp_all", "omega"]) + ")"
    local_proofs = []
    for j, (source, req) in enumerate(zip(sources, requirements, strict=True)):
        local_proofs.append(
            f"private theorem port{index}_{j} {variables} (h : {source}) : {source_expr(req, source_xs)} := by\n"
            f"  classical\n  first | exact h | trivial | omega | (simp_all <;> omega){fallback} | (simp_all [Makoto.Seq.len] <;> omega) | grind\n"
        )
    leaf = f"private def goal{index} : Prop :=\n" + goal["statement"] + "\n"
    leaf += f"theorem leaf{index} : goal{index} := by\n  classical\n"
    intro = binder_args + [f"h{k + 1}" for k in range(len(goal["hyps"]))]
    if intro:
        leaf += "  intro " + " ".join(intro) + "\n"
    leaf += "  apply Classical.byContradiction\n  intro noClaim\n"
    proof = [invoke(f"port{index}_{j}", binder_args + [p]) for j, p in enumerate(source_positions)]
    product = proof[-1]
    for p in reversed(proof[:-1]):
        product = f"⟨{p},{product}⟩"
    applied = invoke(f"cover{index}", [f"0 ≤ {linear(r, source_xs)}" for r in atoms] + [product])
    leaf += f"  have choices := {applied}\n"
    if paths:
        if len(paths) == 1:
            leaf += "  have path0 := choices\n"
        else:
            leaf += (
                "  rcases choices with " + " | ".join(f"path{j}" for j in range(len(paths))) + "\n"
            )
        for j, b in enumerate(dag["branches"]):
            # Passing a negative atom is equivalent to nonnegativity of its discrete negation.
            leaf += f"  · apply {invoke('reject' + str(branch_ids[j]), source_xs)}\n"
            facts = [f"0 ≤ {linear(r, source_xs)}" for r in b]
            if len(facts) > 1:
                leaf += (
                    f"    rcases path{j} with ⟨"
                    + ",".join(f"s{k}" for k in range(len(facts)))
                    + "⟩\n"
                )
                leaf += "    repeat' apply And.intro\n    all_goals first | assumption | omega\n"
            else:
                leaf += "    first | assumption | omega\n"
    else:
        leaf += "  exact choices\n"
    return (
        coverage
        + "\n".join(local_proofs)
        + leaf
        + f"run_cmd checkNativeProofAxioms `cover{index}\nrun_cmd checkNativeProofAxioms `leaf{index}\n"
    )


def class_proof(graph, index, branch):
    """Prove each row from at most two normalized premises, then apply the actual matrix."""
    nodes, edges, reps = graph["nodes"], graph["edges"], graph["representatives"]
    if (
        len(nodes) != len(edges)
        or len(nodes) != len(reps)
        or any(
            any(type(k) is not int or not 0 <= k < i for k in kids) for i, kids in enumerate(edges)
        )
    ):
        raise ValueError("invalid congruence DAG edges")
    if any(not 0 <= k < len(nodes) or reps[k] != k for k in reps):
        raise ValueError("invalid congruence-class representative")
    cols = graph["columns"]
    if cols != sorted(set(cols)) or any(reps[k] != k for k in cols):
        raise ValueError("invalid congruence-class columns")
    if len(graph["branches"]) != 1:
        raise ValueError("this independent class audit requires one arithmetic continuation")
    goal = graph["goal"]
    binders = goal["binders"]
    variables = " ".join(f"({v} : {ty})" for v, ty in binders)
    hvars = [f"h{k + 1}" for k in range(len(goal["hyps"]))]
    props = [*goal["hyps"], "¬ (" + goal["claim"] + ")"]
    proof_args = [*hvars, "counterexample"]
    formals = ["_" + name for name in proof_args]
    binder_args = [v for v, _ in binders]
    coords = [nodes[k] for k in cols]
    rows = graph["branches"][0]
    if len(props) > 14 or len(rows) > 32 or len(nodes) > 1024:
        raise ValueError("congruence audit expansion limit")
    pieces = []
    checks = [(f"classRow{index}_{i}", f"0 ≤ {linear(row, coords)}") for i, row in enumerate(rows)]
    for n, r in enumerate(reps):
        if n != r and r in cols:
            checks.append((f"classMerge{index}_{n}", f"(({nodes[n]}) : Int) = ({nodes[r]})"))
    for name, obligation in checks:
        # Each row is checked independently of the other arithmetic rows. Limiting
        # premise use also prevents a global arithmetic proof from hiding a bad row.
        subsets = (
            [()]
            + [(k,) for k in range(len(props))]
            + [(j, k) for j in range(len(props)) for k in range(j + 1, len(props))]
        )
        options = []
        for chosen in subsets:
            unused = [name for k, name in enumerate(formals) if k not in chosen]
            tactic = ("clear " + " ".join(unused) + "; " if unused else "") + "omega"
            options.append("(" + tactic + ")")
        args = " ".join(f"({n} : {v})" for n, v in zip(formals, props, strict=True))
        pieces.append(
            f"private theorem {name} {variables} {args} : {obligation} := by\n"
            "  classical\n  first | " + " | ".join(options) + "\n"
        )
    leaf = f"private def classGoal{index} : Prop :=\n" + goal["statement"] + "\n"
    leaf += (
        f"theorem classLeaf{index} : classGoal{index} := by\n  classical\n  intro "
        + " ".join(binder_args + hvars)
        + "\n"
    )
    leaf += "  apply Classical.byContradiction\n  intro counterexample\n"
    leaf += "  apply " + invoke(f"reject{branch}", coords) + "\n"
    proofs = [invoke(f"classRow{index}_{i}", binder_args + proof_args) for i in range(len(rows))]
    assembled = proofs[-1]
    for f in reversed(proofs[:-1]):
        assembled = f"⟨{f},{assembled}⟩"
    leaf += "  exact " + assembled + f"\nrun_cmd checkNativeProofAxioms `classLeaf{index}\n"
    return "\n".join(pieces) + leaf


def arithmetic_module(trace, ids):
    bits = ["import Matched\n" + HEADER]
    branches = [[list(map(integer, r)) for r in b] for b in trace["branches"]]
    weights = trace["weights"]
    if len(branches) != len(weights):
        raise ValueError("missing matrix witness")
    for i, (b, w, call) in enumerate(zip(branches, weights, trace["calls"], strict=True)):
        bits.append(accepted(i, b, w, call, ids))
    return "\n".join(bits)


def recursive_transfer(trace):
    """Propose values for unary integer predecessor calls. Lean must prove every guard."""
    (graph,) = trace["classes"]
    source = trace["goal"]
    prefix = source["binders"]
    normalized = graph["goal"]["binders"]
    if normalized[: len(prefix)] != prefix:
        raise ValueError("source binders changed in recursive selector")
    extra = normalized[len(prefix) :]
    if not 1 <= len(extra) <= 4 or any(ty != "Int" for _, ty in extra):
        raise ValueError("a source transfer proof is required for these recursive observations")
    variables = {name for name, ty in prefix if ty == "Int"}
    calls = [
        (f, x)
        for f, x in re.findall(r"\((MakotoPkg\.[\w.]+) (\w+)\)", source["statement"])
        if x in variables
    ]
    if len(set(calls)) != 1:
        raise ValueError(
            "cannot select an unambiguous unary integer call; supply a source transfer proof"
        )
    f, argument = calls[0]
    # This instantiation is a proof-search guess. Kernel reduction on the exact
    # emitted recursive definition checks the actual branch equation afterward.
    witness = []
    for _ in extra:
        witness.append(f"({f} {argument})")
        argument = f"({argument}-(1 : Int))"
    params = [v for v, _ in prefix]
    premises = [f"h{k + 1}" for k in range(len(source["hyps"]))]
    return (
        "  intro "
        + " ".join(params + premises)
        + "\n  apply classLeaf0 "
        + " ".join(params + witness)
        + "\n"
        + "  all_goals first | assumption | (intro h; omega) | (intro h; rw ["
        + f
        + ".eq_def]; simp_all <;> first | rfl | omega) | omega\n"
    )


def contextual_transfer(trace):
    """Try definitional equality, then a literal quotient with its proved guard rows."""
    source = trace["goal"]
    expanded = trace["dags"][0]["goal"]
    prefix = source["binders"]
    if expanded["binders"] == prefix:
        return "  exact leaf0\n"
    if expanded["binders"][:-1] != prefix or expanded["binders"][-1][1] != "Int":
        raise ValueError("a checked source transfer is required for these added columns")
    choices = set(re.findall(r"\((\w+) / \((\d+) : Int\)\)", source["statement"]))
    if len(choices) != 1:
        raise ValueError("ambiguous source quotient; supply a checked transfer proof")
    x, d = choices.pop()
    if (x, "Int") not in map(tuple, prefix) or int(d) <= 0:
        raise ValueError("expected an integer binder and a positive divisor")
    binders = [v for v, _ in prefix]
    premises = [f"h{k + 1}" for k in range(len(source["hyps"]))]
    return (
        "  intro "
        + " ".join(binders + premises)
        + "\n"
        + f"  have division := NativeProof.Derivation.division_rows {x} {d} (by decide)\n"
        + "  apply leaf0 "
        + " ".join(binders)
        + f" ({x}/{d})\n  all_goals first | assumption | omega\n"
    )


def module(trace, ids, source_bridge):
    prepared(trace)
    bits = ["import Matrices\nimport MakotoPkg.Defs\n" + HEADER]
    branches = trace["branches"]
    offset = 0
    for i, dag in enumerate(trace["dags"]):
        count = len(dag["branches"])
        if dag["branches"] != trace["branches"][offset : offset + count]:
            raise ValueError("unmapped arithmetic leaf in selector")
        bits.append(gate_proof(dag, i, list(range(offset, offset + count))))
        offset += count
    for i, graph in enumerate(trace.get("classes", [])):
        count = len(graph["branches"])
        if graph["branches"] != trace["branches"][offset : offset + count]:
            raise ValueError("unmapped congruence arithmetic leaf")
        bits.append(class_proof(graph, i, offset))
        offset += count
    if offset != len(branches) and (trace["dags"] or branches != [[["-1"]]]):
        raise ValueError("no independent transfer rule for an intermediate selector leaf")
    bits += [
        "def original : Prop :=\n" + trace["statement"] + "\n",
        "theorem source : original := by\n",
    ]
    if len(trace["dags"]) == 1 and trace["statement"] == trace["dags"][0]["goal"]["statement"]:
        bits.append("  exact leaf0\n")
    elif source_bridge:
        bits.append(source_bridge + "\n")
    elif len(trace["dags"]) == 1 and not trace.get("classes"):
        bits.append(contextual_transfer(trace))
    elif len(trace.get("classes", [])) == 1 and not trace["dags"]:
        bits.append(recursive_transfer(trace))
    else:
        raise ValueError("a checked source-to-normalized-goal transfer proof is required")
    bits.append("run_cmd checkNativeProofAxioms `source\n")
    return "\n".join(bits)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--package", type=Path, required=True)
    p.add_argument("--goal", required=True)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--release",
        action="store_true",
        help="build and independently verify a native release in the supplied package before selecting its evidence",
    )
    group.add_argument(
        "--evidence", type=Path, help="an existing canonical native evidence artifact"
    )
    group.add_argument(
        "--selector",
        help="produce the named alternative and feed its exact canonical bytes through ordinary replay",
    )
    p.add_argument(
        "--source-bridge",
        type=Path,
        help="Lean proof body transferring the audited normalized goals to the original source proposition",
    )
    p.add_argument("--harness", type=Path, help="prebuilt kamotsu unit-test executable")
    p.add_argument("--runner", type=Path, help="prebuilt native_kernel_audit example")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    if args.harness:
        harness = args.harness.resolve(strict=True)
    else:
        build = subprocess.check_output(
            [
                "cargo",
                "test",
                "--locked",
                "--offline",
                "-p",
                "kamotsu",
                "--lib",
                "--no-run",
                "--message-format=json-render-diagnostics",
            ],
            cwd=ROOT,
            text=True,
        )
        (harness,) = [
            x["executable"]
            for x in map(json.loads, build.splitlines())
            if x.get("executable") and x["target"]["kind"] == ["lib"]
        ]
    with tempfile.TemporaryDirectory(prefix="makoto-lowering-replay-") as tmp:
        where = Path(tmp).resolve()
        output = where / "trace.json"
        env = dict(
            os.environ,
            MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)),
            MAKOTO_AUDIT_GOAL=args.goal,
            MAKOTO_AUDIT_EVIDENCE=str(
                args.evidence.resolve(strict=True) if args.evidence else where / "selected.evidence"
            ),
            MAKOTO_AUDIT_SELECTOR="released" if args.release else (args.selector or ""),
            MAKOTO_AUDIT_TRACE=str(output),
        )
        native_env = dict(env, ELAN_HOME=str(where / "absent-elan"))
        subprocess.run([harness, "--ignored", "--exact", TEST], env=native_env, check=True)
        trace = json.loads(output.read_text())
        if trace["id"] != args.goal or (args.selector and trace["selector"] != args.selector):
            raise ValueError("unexpected replay")
        # The observer wraps an already parsed canonical Core in a JSON trace.
        # Reconstruct its byte representation and bind the whole program to the
        # production pin, including declarations outside the extracted quartet.
        canonical = json.dumps(trace["kernel"], ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
        core.check_core_pin(canonical)
        decl, ids = core.declaration(trace["kernel"]["fns"])
        if args.runner:
            if core.core_bytes(core.runner(args.runner)) != canonical:
                raise ValueError(
                    "independent frontend run differs from the verifier's live program"
                )
        (where / "Matched.lean").write_text(
            HEADER
            + decl
            + "\n"
            + core.comparison_proof(ids["greater"])
            + core.addition_proof(ids["add_at"])
            + core.product_proof(ids["add_product"], ids["add_at"])
            + core.matrix_template(ids)
        )
        (where / "MakotoPkg").mkdir()
        (where / "MakotoPkg/Defs.lean").write_text(trace["definitions"])
        bridge = args.source_bridge.read_text() if args.source_bridge else None
        (where / "Matrices.lean").write_text(arithmetic_module(trace, ids))
        (where / "Checked.lean").write_text(module(trace, ids, bridge))
        lean, checker = [
            subprocess.check_output(["lake", "env", "which", name], cwd=FORMAL, text=True).strip()
            for name in ("lean", "leanchecker")
        ]
        env["LEAN_PATH"] = os.pathsep.join([str(where), str(FORMAL / ".lake/build/lib/lean")])
        for name in ("Matched", "MakotoPkg/Defs", "Matrices", "Checked"):
            options = ["-Dlinter.unusedVariables=false"] if name == "MakotoPkg/Defs" else []
            subprocess.run(
                [lean, "-DwarningAsError=true", *options, "-o", name + ".olean", name + ".lean"],
                cwd=where,
                env=env,
                check=True,
            )
            subprocess.run([checker, name.replace("/", ".")], cwd=where, env=env, check=True)
        if args.controls:

            def fail_control(label, bad, marker):
                path = where / (label + ".lean")
                path.write_text(bad)
                proc = subprocess.run(
                    [lean, "-DwarningAsError=true", path.name],
                    cwd=where,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode == 0 or marker not in proc.stdout + proc.stderr:
                    raise ValueError(
                        f"unexpected control {label}: {proc.returncode} {proc.stdout[-600:]}"
                    )

            good = (where / "Checked.lean").read_text()
            if trace["dags"]:
                # Delete the last genuine sibling while retaining the other continuations.
                cover = re.search(
                    r"^theorem cover0 [^\n]+\n  classical\n  grind\n", good, re.MULTILINE
                )
                if not cover:
                    raise ValueError("missing cover declaration")
                head, sep, continuation = cover[0].partition(" → (")
                if not sep:
                    raise ValueError("missing coverage continuation")
                alternatives = continuation.split(") := by", 1)[0].split(" ∨ ")
                remaining = " ∨ ".join(alternatives[:-1]) or "False"
                broken = (
                    "import Matched\n"
                    + HEADER
                    + head
                    + f" → ({remaining}) := by\n  classical\n  grind\n"
                )
                fail_control("DroppedBranch", broken, "error: `grind` failed")
            elif trace.get("classes"):
                graph = trace["classes"][0]
                n, r = next(
                    (i, v)
                    for i, v in enumerate(graph["representatives"])
                    if i != v and v in graph["columns"]
                )
                g = graph["goal"]
                binders = " ".join(f"({n} : {ty})" for n, ty in g["binders"])
                hypotheses = " ".join(f"(_h{k} : {v})" for k, v in enumerate(g["hyps"]))
                # Perturb the actual equality of two distinct serialized term nodes.
                # The positive source assumptions alone are consistent.
                wrong = f"example {binders} {hypotheses} : (({graph['nodes'][n]}) : Int) = ({graph['nodes'][r]})+1 := by omega\n"
                fail_control(
                    "WrongClass",
                    "import MakotoPkg.Defs\n" + HEADER + wrong,
                    "omega could not prove",
                )
            else:
                raise ValueError("no graph for a structural negative control")
            i = next(i for i, ws in enumerate(trace["weights"]) if any(ws))
            # Keep the same real cells and dimensions, but let the submitted weights all be zero.
            bad_rows = [list(map(integer, r)) for r in trace["branches"][i]]
            observed = trace["calls"][i]
            flipped = dict(observed, cells=observed["cells"].copy())
            flipped["cells"][0] ^= 1
            try:
                accepted(i, bad_rows, trace["weights"][i], flipped, ids)
            except ValueError as exc:
                if "observed interpreter arguments differ" not in str(exc):
                    raise
            else:
                raise ValueError("accepted a flipped sign word at the interpreter boundary")
            call = dict(observed, weights=[0] * len(observed["weights"]))
            corrupt = (
                "import Matched\n"
                + HEADER
                + f"example : {core.matrix_observation(call, ids)} = some (.flag true,none) := by decide +kernel\n"
            )
            fail_control("WrongWeights", corrupt, "is false")
        print(
            f"Replayed {trace['id']} ({trace['selector']}), {len(trace['dags'])} Boolean DAGs, {len(trace.get('classes', []))} congruence DAGs, {len(trace['branches'])} checked matrices"
            + (" and three rejected controls." if args.controls else ".")
        )


if __name__ == "__main__":
    main()
