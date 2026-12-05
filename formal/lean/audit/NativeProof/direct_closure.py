"""Bind signed direct closure matrices and their source statements to the released evidence bytes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import receipt_identity as identity
import recursive_domains as modules
import signed_bounds as signed
import statement_syntax

OBS = "native_proof::audit::export_direct_receipts"
HEADER = """import ClosureKernel
import SignedDefs
open NativeProof NativeProof.EvidenceReplay NativeProof.DirectClosureReceipt
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
"""


def require(test, why):
    if not test:
        raise ValueError(why)


def roots_needed(graph):
    """Find ports from the original signed roots. Lean checks the resulting implication."""
    nodes = graph["nodes"]
    *roots, (claim, polarity) = graph["roots"]
    require(polarity is False and all(p is True for _, p in roots), "unexpected root signs")
    facts = {}
    def collect(i, value, position):
        if (i,value) in facts:
            return
        facts[i,value] = position
        op, *args = nodes[i]
        if op == "not":
            collect(args[0], not value, position)
        elif (op, value) in (("and", True), ("or", False)):
            for arg in args:
                collect(arg, value, position)
    for position, (node, positive) in enumerate(roots):
        collect(node, positive, position)

    @functools.cache
    def need(i, value):
        op, *args = nodes[i]
        if op == "constant" and args[0] is value:
            return set()
        if (i, value) in facts:
            return {facts[i,value]}
        if op == "not":
            return need(args[0], not value)
        if op in ("and","or"):
            x, y = (need(node, value) for node in args)
            if (op == "and") == value:
                return x | y if x is not None and y is not None else None
            return min((a for a in (x,y) if a is not None), key=len, default=None)
        return None
    short = need(claim, True)
    return short if short is not None else minimum_support(graph, roots, claim)



def minimum_support(graph, roots, claim):
    """Use a Tseitin encoding to suggest a small set of source ports for Lean's truth table."""
    clauses = []
    for i, (op, *args) in enumerate(graph["nodes"], 1):
        if op == "atom":
            continue
        if op == "constant":
            clauses.append([i if args[0] else -i])
            continue
        a, *tail = [node+1 for node in args]
        if op == "not":
            clauses.extend(([i,a], [-i,-a]))
            continue
        b, = tail
        rules = {
            "and": [[-i,a], [-i,b], [i,-a,-b]],
            "or": [[i,-a], [i,-b], [-i,a,b]],
            "iff": [[-i,-a,b], [-i,a,-b], [i,a,b], [i,-a,-b]],
        }
        clauses.extend(rules[op])

    def satisfiable(cs):
        while cs:
            if [] in cs:
                return False
            unit = next((c[0] for c in cs if len(c) == 1), None)
            if unit is None:
                choice = min(cs, key=len)[0]
                return satisfiable(cs+[[choice]]) or satisfiable(cs+[[-choice]])
            cs = [[x for x in c if x != -unit] for c in cs if unit not in c]
        return True

    def closes(positions):
        return not satisfiable(clauses + [[roots[j][0]+1] for j in positions] + [[-claim-1]])

    chosen = list(range(len(roots)))
    if not closes(chosen):
        return None
    for j in chosen[:]:
        proposed = [i for i in chosen if i != j]
        if closes(proposed):
            chosen = proposed
    return set(chosen)


def row_expr(row, columns):
    """Interpret the compact observed row using each binder's mathematical value."""
    c, *ks = map(identity.dag.integer, row)
    parts = [] if c == 0 else [f"({c} : Int)"]
    for k,x in zip(ks, columns, strict=True):
        if k:
            parts.append(x if k == 1 else f"(({k} : Int) * ({x}))")
    return "(0 ≤ (" + (" + ".join(parts) or "(0 : Int)") + "))"


def inconsistent_support(graph, selected):
    """Check whether the selected signed roots already entail False."""
    false_node = len(graph["nodes"])
    reduced = dict(graph, nodes=graph["nodes"]+[["constant", False]],
                   roots=[graph["roots"][j] for j in sorted(selected)]+[[false_node, False]])
    return roots_needed(reduced) is not None


def carrier(t):
    if t in (["Int"],["Bool"],["Prop"],["Unit"]):
        return t[0]
    if t[0] in ("List","Option") and len(t) == 2:
        return t[0] + " " + ("("+carrier(t[1])+")" if len(t[1])>1 and t[1][0]!="Named" else carrier(t[1]))
    if t[0] == "Named" and len(t) == 3 and all(re.fullmatch(r"[a-zA-Z0-9_]+",x) for x in t[1:]):
        return f"MakotoPkg.m_{t[1]}.T_{t[2]}"
    raise ValueError(f"unexpected declared carrier {t!r}")


def proof(i, raw, g, needed, base, goal_digest, data, changed_digest, proved_width):
    name, binders, premises, claim, printed, names = raw
    typed = list(zip(names,(carrier(k) for _,k in binders),strict=True))
    signature = " ".join(f"({n} : {t})" for n,t in typed)
    columns = [identity.dag.column_value(*typed[j]) for j in g["columns"]]
    width = len(columns)
    lines = printed.splitlines()[1:] if typed else printed.splitlines()
    require(len(lines) == len(premises)+1, f"unexpected statement layout {name}")
    own = {}
    @functools.cache
    def expr(index):
        op, *args = g["nodes"][index]
        if op == "atom":
            own[index] = row_expr(args[0],columns)
            return f"(.atom {index})",own[index]
        if op == "constant":
            b, = args
            return f"(.literal {str(b).lower()})",str(b)
        children = [expr(j) for j in args]
        if op == "not":
            (a,x), = children
            return f"(.neg {a})",f"(¬{x})"
        (a,x),(b,y) = children
        cons, sign = {"and":("both","∧"),"or":("either","∨"),"iff":("equiv","↔")}[op]
        return f"(.{cons} {a} {b})",f"({x} {sign} {y})"

    roots, claim_node = g["roots"][:-1], g["roots"][-1][0]
    selected = [expr(roots[k][0]) for k in sorted(needed)]
    (goal_form, goal_text) = expr(claim_node)
    included = list(reversed([j for j,flag in enumerate(g["included"]) if flag]))
    args = " ".join(names)
    declarations = []
    calls = []
    tactic = """  classical
  first | exact h | trivial | omega | (simp_all [Makoto.Seq.len] <;> omega) | grind"""
    for n,(root,(_,value)) in enumerate(zip(sorted(needed),selected,strict=True)):
        if root < len(included):
            h = included[root]+1
            line = lines[h-1].strip()
            prefix = f"(h{h} : "
            require(line.startswith(prefix) and line.endswith(") →"), f"premise {h} changed for {name}")
            original = line[len(prefix):-3]
            declarations.append(f"private theorem port{n} {signature} (h : {original}) : {value} := by\n{tactic}")
            calls.append(f"(port{n} {args} h{h})")
        else:
            declarations.append(f"private theorem port{n} {signature} : {value} := by\n  simp [Makoto.Seq.len]")
            calls.append(f"(port{n} {args})")
    conclusion = lines[-1].strip()
    declarations.append(f"private theorem portClaim {signature} (h : {goal_text}) : {conclusion} := by\n{tactic}")
    atom_model = "fun _ => False" if not own else ("fun\n" + "\n".join(
        f"    | {j} => {v}" for j,v in sorted(own.items())) + "\n    | _ => False")
    ps = "["+",".join(t for t,_ in selected)+"]"
    given = ("intro p member; simp [ps] at member" if not selected else
             "intro p member\n    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at member\n    "
             +"rcases member with "+" | ".join("rfl" for _ in selected)+"\n    "
             +"\n    ".join(f"· exact {p}" for p in calls))
    intro = " ".join([*names,*(f"h{j+1}" for j in range(len(premises)))])
    # An inconsistent branch already entails False. Test that it reopens
    # after removing the contradiction, preserving all ports in every
    # satisfiable branch.
    altered_ports = "[]" if inconsistent_support(g, needed) else "ps"
    width_binder = "" if proved_width else f"(ran : MixedReceipt.invoke receiptKernel 8192 (matrix {width}) [1] = true)"
    width_proof = f"width{width}" if proved_width else "ran"
    source_proof = ("checked _ _ _ _ _ _ _ coreAccepted" if proved_width else
                    "checkedWith _ _ _ _ _ _ accepted")
    return f"""namespace Closure{i}
{chr(10).join(declarations)}
private def ps : List Form := {ps}
private def goal : Form := {goal_form}
private def e : Expected := ⟨EvidenceSource.profile,{signed.mixed.digest(base)},{json.dumps(name)},{signed.mixed.digest(goal_digest)}⟩
private def bytes : Bytes := {signed.mixed.dag.arr(map(str,data))}
private theorem packed : EvidenceWire.canonical (certificate e) = some bytes := by decide +kernel
theorem accepted : replayWith (fallbackWitness {width}) ps goal {width} e bytes = some () :=
  verifiedWith _ _ _ _ _ _ (by decide) rfl rfl (by decide) packed (by decide)
theorem coreAccepted {width_binder} :
    replay ps goal {width} receiptKernel 8192 e bytes = some () :=
  verified _ _ _ _ _ _ _ (by decide) rfl rfl (by decide) packed {width_proof}
theorem printed : {printed} := by
  classical
  {("intro "+intro) if intro else "skip"}
  let v : Nat → Prop := {atom_model}
  have ports : ∀ p ∈ ps, holds v p := by
    {given}
  exact portClaim {args} ({source_proof} v ports)
theorem wrongClaim : replayWith (fallbackWitness {width}) {altered_ports} (.literal false) {width} e bytes = none :=
  refusedWith _ _ _ _ _ _ (by decide)
theorem alteredBytes : replayWith (fallbackWitness {width}) ps goal {width} e (bytes ++ [32]) = none :=
  appendedWith _ _ _ _ _ _ accepted
private def changed : Expected := {{ e with goal := {signed.mixed.digest(changed_digest)} }}
theorem wrongSourceClaim : replayWith (fallbackWitness {width}) ps goal {width} changed bytes = none :=
  changedGoalWith _ _ _ _ _ _ accepted _ _ _ _ _ (by decide)
run_cmd checkNativeProofAxioms `Closure{i}.coreAccepted
run_cmd checkNativeProofAxioms `Closure{i}.printed
run_cmd checkNativeProofAxioms `Closure{i}.wrongClaim
run_cmd checkNativeProofAxioms `Closure{i}.alteredBytes
run_cmd checkNativeProofAxioms `Closure{i}.wrongSourceClaim
end Closure{i}
"""


def full_corpus(raw, archive, graphs):
    manifest = json.loads(archive.read_bytes())
    statements = [[x[0], x[4]] for x in raw["goals"]]
    inventory = {"definitions":raw["definitions"], "statements":statements}
    evidence = archive.with_suffix(".evidence")
    identity.check(manifest, inventory, lambda k: (evidence/k).read_bytes())
    selected, report = [], []
    for goal,ob in zip(raw["goals"], manifest["obligations"], strict=True):
        data = (evidence/identity.file_key(ob["evidence"])).read_bytes()
        cert = json.loads(data)
        if cert["translation"] != "direct":
            continue
        name = goal[0]
        item = graphs.pop(name)
        require(item["evidence"] == ob["evidence"], "graph bound to foreign evidence")
        g = item["graph"]
        width = len(g["columns"])
        require(len(g["included"]) == len(goal[2]) and g["columns"] == sorted(set(g["columns"]))
                and all(0 <= column < len(goal[1]) for column in g["columns"]),
                "unexpected retained-premise or source-column inventory")
        zero = g["branches"] == [[["-1"]+["0"]*width]]
        needed = roots_needed(g) if zero else None
        if zero:
            require(needed is not None, f"no propositional closure found for fallback receipt {name}")
            require(cert["weights"] == [[1]], "unexpected direct fallback weights")
            selected.append((goal,g,needed,manifest["base"],ob["goal"],data))
        report.append({"id":name, "evidence":ob["evidence"], "claim":goal[3], "premises":goal[2],
                       "binders":goal[1], "supportedPremises":g["included"], "columns":g["columns"],
                       "branches":len(g["branches"]), "sentinel":zero, "qualified":needed is not None,
                       "inconsistentSupport":inconsistent_support(g,needed) if zero else None})
    require(not graphs, "unexpected direct receipt")
    return selected,report


def kernel_unit(cases, ids):
    widths = sorted({len(case[1]["columns"]) for case in cases})
    return """import Matched
import audit.NativeProof.DirectClosureReceipt
open NativeProof DirectClosureReceipt
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
def receiptKernel : DirectAffineGoal.Kernel := """ + signed.kernel_term(ids) + """
#eval show IO Unit from do
  for w in (""" + str(widths) + """ : List Nat) do
    unless MixedReceipt.invoke receiptKernel 8192 (matrix w) [1] do
      throw (IO.userError s!"pinned Core rejected projected width {w}")
"""

def source_mutation(cases, raw, archive, work, lean_path):
    """Change each original claim, keeping its binders, premises and evidence bytes."""
    goals = [case[0] for case in cases]
    terms = [(bs, ps, ["True"] if claim == ["False"] else ["False"])
             for _, bs, ps, claim, _, _ in goals]
    changed = statement_syntax.render(terms, lean_path, work)
    statements = []
    for (name, _, _, _, statement, names), (text, spellings) in zip(goals, changed, strict=True):
        require(spellings == names and text != statement, f"source claim failed to change for {name}")
        statements.append((name, text))
    manifest = json.loads(archive.read_bytes())
    # An individual goal digest depends only on its statement, definitions, prelude and rules.
    _, _, hashes, _ = identity.domain_inputs(raw["definitions"], statements, manifest["toolchain"])
    changed_hash = dict(hashes)
    for case in cases:
        require(changed_hash[case[0][0]] != case[4], f"changed claim retained its signed goal for {case[0][0]}")
    if statements:
        name, text = statements[0]
        one_change = [(row[0], text if row[0] == name else row[4]) for row in raw["goals"]]
        _, _, _, base = identity.domain_inputs(raw["definitions"], one_change, manifest["toolchain"])
        require(base != manifest["base"], f"changed claim retained the full replay base for {name}")
    return changed_hash

def prove_widths(lean, env, work, cases, cache):
    """Prove the actual pinned interpreter invocation in independent small modules.

    Each projected width reuses the same matrix and weights across all receipts.
    Separate modules release evaluator memory between different instantiations.
    """
    widths = sorted({len(case[1]["columns"]) for case in cases}, reverse=True)

    def compile_width(width):
        name = f"ClosureWidth{width}"
        if cache and (cache / f"{name}.olean").is_file():
            subprocess.run([lean / "leanchecker", name], cwd=work, env=env, check=True)
            return
        source = f"""import ClosureKernel
open NativeProof DirectClosureReceipt
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
theorem width{width} : MixedReceipt.invoke receiptKernel 8192 (matrix {width}) [1] = true := by decide +kernel
run_cmd checkNativeProofAxioms `width{width}
"""
        modules.run_module(lean, env, work, name, source)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_width, widths))
    print(f"Kernel-checked the audited Core invocation at all {len(widths)} projected widths.")


def check_refusals(lean, env, work, report, proved_widths):
    """Instantiate negative controls against each receipt's own inferred ports and bytes."""
    checked = [row for row in report if row["qualified"]]
    if not checked:
        return
    source = [f"import ClosureBatch{j}" for j in range(0, len(checked), 24)]
    source.append("""
open NativeProof EvidenceReplay DirectClosureReceipt
namespace ClosureControls
section
variable {ps : List Form} {g : Form} {w : Nat} {e next : Expected} {bytes : Bytes}
variable {backend : Matrix → Weights → Bool} {k : DirectAffineGoal.Kernel} {fuel : Nat}

def impossible (_ : replayWith backend ps g w e bytes = some ()) : Prop :=
  ∀ v, ¬ (∀ p ∈ ps, holds v p)
theorem impossible_of_closes (ok : replayWith backend ps g w e bytes = some ())
    (bad : closes ps (.literal false) = true) : impossible ok := by
  intro v hyps
  exact closes_sound ps (.literal false) bad v hyps

def refusedByCore (_ : replay ps g w k fuel e bytes = some ())
    (_ : replayWith backend ps g w next bytes = none) : Prop :=
  replay ps g w k fuel next bytes = none ∧ replay ps g w k fuel e (bytes ++ [32]) = none
theorem coreRefuses (ok : replay ps g w k fuel e bytes = some ())
    (changed : replayWith backend ps g w next bytes = none)
    (different : e.goal ≠ next.goal) : refusedByCore ok changed :=
  ⟨changedGoalWith _ _ _ _ _ _ ok _ _ _ _ _ different, appended _ _ _ _ _ _ _ ok⟩
end
""")
    for i, row in enumerate(checked):
        if row["inconsistentSupport"]:
            source.append(f"theorem impossible{i} : impossible Closure{i}.accepted := "
                          "impossible_of_closes _ (by decide)")
            source.append(f"run_cmd checkNativeProofAxioms `ClosureControls.impossible{i}")
        if proved_widths:
            source.append(f"theorem negatives{i} : refusedByCore Closure{i}.coreAccepted "
                          f"Closure{i}.wrongSourceClaim := coreRefuses _ _ (by decide)")
            source.append(f"run_cmd checkNativeProofAxioms `ClosureControls.negatives{i}")
    source.append("end ClosureControls")
    modules.run_module(lean, env, work, "ClosureRefusals", "\n".join(source)+"\n")


def qualify(args):
    archive = args.archive.resolve(strict=True)
    harness = (args.harness or identity.dag.lib_test_harness()).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-direct-closure-") as tmp:
        work = Path(tmp).resolve()
        env = dict(os.environ,MAKOTO_AUDIT_ARCHIVE=str(archive),MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)))
        for test,file in [(statement_syntax.OBSERVER,"syntax"),(OBS,"graphs")]:
            subprocess.run([harness,"--exact",test,"--ignored"],env=dict(env,MAKOTO_AUDIT_TRACE=str(work/file)),check=True)
        raw = json.loads((work/"syntax").read_bytes())
        graphs = [json.loads(line) for line in (work/"graphs").read_text().splitlines()]
        # Bind the entire original Ukehi declaration, every hypothesis and the
        # claim independently to their released text before extracting any port.
        syntax_work = work/"syntax-check"
        syntax_work.mkdir()
        statement_syntax.audit(raw,archive,args.lean_path.resolve(),syntax_work)
        by_id = {item["id"]: item for item in graphs}
        require(len(graphs) == len(by_id), "duplicate obligation in observed direct receipts")
        cases,report = full_corpus(raw,archive,by_id)
        changed_hash = source_mutation(cases, raw, archive, syntax_work, args.lean_path.resolve())
        lean, env, ids = signed.prepare(work,args.lean_path,args.runner)
        modules.run_module(lean, env, work, "SignedDefs", raw["definitions"], library=True)
        modules.run_module(lean, env, work, "ClosureKernel", kernel_unit(cases,ids))
        if args.prove_widths:
            if args.width_cache:
                env["LEAN_PATH"] += os.pathsep + str(args.width_cache.resolve(strict=True))
            prove_widths(lean, env, work, cases, args.width_cache)
        def compile_batch(j):
            positions = range(j,min(len(cases),j+24))
            imports = ""
            if args.prove_widths:
                widths = sorted({len(cases[i][1]["columns"]) for i in positions})
                imports = "".join(f"import ClosureWidth{w}\n" for w in widths)
            text = imports+HEADER+"\n".join(
                proof(i,*cases[i],changed_hash[cases[i][0][0]],args.prove_widths) for i in positions)
            modules.run_module(lean,env,work,f"ClosureBatch{j}",text)
            print(f"Checked signed fallback receipts {j+1}–{positions.stop} of {len(cases)}.", flush=True)
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(compile_batch, range(0,len(cases),24)))
        check_refusals(lean, env, work, report, args.prove_widths)
        if args.inventory:
            with tempfile.TemporaryDirectory(dir=args.inventory.parent) as output:
                completed = Path(output) / "inventory.json"
                completed.write_text(json.dumps(report, ensure_ascii=False)+"\n")
                completed.replace(args.inventory)
        print(f"{len(report)} native direct receipts replayed, {sum(i['sentinel'] for i in report)} fallback matrices, "
              f"{len(cases)} checked source-to-receipt implications. Every changed source claim and appended byte was refused. "
              f"The false graph claim required removing contradictory premises in {sum(i['inconsistentSupport'] is True for i in report)} cases.")


def controls():
    graph = {"nodes":[["atom",["0","1"]],["atom",["-1","2"]],["and",0,1]],"roots":[[2,True],[0,False]]}
    require(roots_needed(graph) == {0}, "lost left conjunct")
    require(roots_needed(dict(graph,roots=[[0,True],[2,False]])) is None, "invented the right conjunct")
    require(roots_needed(dict(graph,roots=[[1,True],[0,False]])) is None, "merged different arithmetic atoms")
    contradiction = {"nodes":[["constant",False]], "roots":[[0,False]]}
    require(roots_needed(contradiction) is None, "false claim has a graph closure")
    implication = {"nodes":[["atom",["0","1"]],["atom",["0","2"]],["not",0],["or",2,1]],
                   "roots":[[3,True],[0,True],[1,False]]}
    require(roots_needed(implication) == {0,1}, "lost modus ponens support")
    require(roots_needed(dict(implication, roots=[[3,True],[1,True],[0,False]])) is None,
            "accepted the converse of an implication")
    print("Checked modus ponens, its false converse, direct closure selection, the false conjunction converse and distinct graph atoms.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--package", type=Path)
    cli.add_argument("--archive", type=Path)
    cli.add_argument("--harness", type=Path)
    cli.add_argument("--runner", type=Path)
    cli.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL/".lake/build/lib/lean")
    cli.add_argument("--inventory", type=Path, help="write source syntax, graph shape and qualification status by obligation ID")
    cli.add_argument("--prove-widths", action="store_true", help="prove each measured Core invocation and apply it to the signed proposition and refusal controls")
    cli.add_argument("--width-cache", type=Path, help="reuse previously checked ClosureWidth modules after replay against this release's Core")
    args = cli.parse_args()
    if args.width_cache and not args.prove_widths:
        cli.error("--width-cache requires --prove-widths")
    if args.controls:
        controls()
    if args.package is not None or args.archive is not None:
        if args.package is None or args.archive is None:
            cli.error("supply both --package and --archive")
        qualify(args)
    elif not args.controls:
        cli.error("supply a release or --controls")
