"""Reconstruct released Ukehi statements from every original syntax node and binder spelling."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import receipt_identity as identity


HERE = Path(__file__).resolve().parent
FORMAL = identity.dag.FORMAL
OBSERVER = "native_proof::audit::export_statement_syntax"


def render(rows, lean_path, work):
    source = work / "input.jsonl"
    with source.open("w", encoding="utf-8") as out:
        for binders, premises, claim in rows:
            out.write(json.dumps([binders, premises, claim], separators=(",", ":"), ensure_ascii=False) + "\n")
    driver = work / "Print.lean"
    driver.write_text((HERE / "StatementRun.lean.in").read_text())
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lean_path), str(FORMAL / ".lake/build/lib/lean")]))
    run = subprocess.run([lean, "-DwarningAsError=true", "--run", driver, source], cwd=work, env=env,
                         encoding="utf-8", stdout=subprocess.PIPE)
    if run.returncode:
        raise RuntimeError(f"statement printer failed with exit {run.returncode}: {run.stdout[-1500:]}")
    data = run.stdout
    # Canonical statements can contain Unicode line separators inside strings.
    return [json.loads(line) for line in data.rstrip("\n").split("\n")] if data else []


def audit(inventory, archive, lean_path, work):
    goals = inventory["goals"]
    results = render(((bs, ps, c) for _, bs, ps, c, _, _ in goals), lean_path, work)
    regenerated = []
    for (goal, _, _, _, printed, names), result in zip(goals, results, strict=True):
        if result != [printed, names]:
            raise ValueError(f"independent statement printer disagrees on {goal}: {result!r} vs {[printed, names]!r}")
        regenerated.append([goal, result[0]])
    ofuda = json.loads(archive.read_bytes())
    count = identity.check(ofuda, {"definitions": inventory["definitions"], "statements": regenerated},
                           lambda key: (archive.with_suffix(".evidence") / key).read_bytes())
    print(f"Reconstructed {count} original statements and matched every released goal, evidence and base digest.",
          flush=True)
    return count


def controls(lean_path, work):
    integer, prop = ["Int"], ["Prop"]
    x = [1, ["Fixed", "x"]]
    z = [2, ["Fixed", "z0"]]
    shadow = [3, ["Fixed", "x"]]
    w = [4, ["Witness"]]
    m = [5, ["MatchLet"]]
    v = lambda i: ["Var", i]
    eq = lambda a, b: ["Infix", "Eq", a, b]
    true = ["True"]
    bindings = [[x, integer], [z, integer]]
    # Explicitly force a z0 collision, then close and reopen the same spelling.
    nested = ["Forall", shadow, integer, eq(v(3), v(1))]
    guarded = ["Dite", w, true, v(4), v(4)]
    let = ["Let", m, integer, v(1), v(5)]
    qualified = "<main::Key as main::Ranked>::le"
    instance = "count<key::Key>"
    lengths = "copy<[u8;2],4>"
    view = "string::String::view"
    table = "collections::HashMap<string::String,Vec<u8>>::view"
    cases = [
        ([[], [], ["SpecFn", "main", "view"]], ["MakotoPkg.m_main.sf_view", []]),
        ([[], [], ["SpecFn", "string", view]], ["MakotoPkg.m_string.sf_0" + view.encode().hex(), []]),
        ([[], [], ["SpecFn", "collections", table]], ["MakotoPkg.m_collections.sf_0" + table.encode().hex(), []]),
        ([[], [], ["SpecFn", "main", qualified]], ["MakotoPkg.m_main.sf_0" + qualified.encode().hex(), []]),
        ([[], [], ["SpecFn", "sorted", instance]], ["MakotoPkg.m_sorted.sf_0" + instance.encode().hex(), []]),
        ([[], [], ["SpecFn", "main", lengths]], ["MakotoPkg.m_main.sf_0" + lengths.encode().hex(), []]),
        ([bindings, [nested, nested], eq(let, v(1))],
         ["∀ (x : Int) (z0 : Int),\n  (h1 : ∀ z1 : Int, z1 = x) →\n  (h2 : ∀ z2 : Int, z2 = x) →\n  (let m0 : Int := x; m0) = x", ["x", "z0"]]),
        ([[], [guarded], guarded], ["(h1 : if c1 : True then c1 else c1) →\nif c2 : True then c2 else c2", []]),
        ([[], [], ["Let", m, integer, v(5), v(5)]], None),
        ([[], [], ["Dite", w, v(4), true, true]], None),
        ([[], [], ["Match", ["Hole"], [[["Some", x], v(1)], [["None"], v(1)]]]], None),
        ([[], [], ["Infix", "Imp", ["False"], ["Not", ["False"]]]], ["False → (¬False)", []]),
        ([[], [], ["Infix", "Lt", ["Int", "2"], ["Int", "1"]]], ["(2 : Int) < (1 : Int)", []]),
        ([[], [], ["Infix", "Lt", ["Int", "1"], ["Int", "2"]]], ["(1 : Int) < (2 : Int)", []]),
        ([[[x, ["List", ["Option", integer]]]], [], ["Proj", ["Proj", v(1), "f_a"], "f_b"]],
         ["∀ (x : List (Option Int)),\n  x.f_a.f_b", ["x"]]),
        ([[[x, ["Option", ["Vector", ["List", integer]]]]], [], eq(v(1), v(1))],
         ["∀ (x : Option (Makoto.V2.Vec (List Int))),\n  x = x", ["x"]]),
        ([[[x, ["Map", ["Set", integer], ["Map", integer, ["List", integer]]]]], [], true],
         ["∀ (x : (Int → Bool) → Option (Int → Option (List Int))),\n  True", ["x"]]),
        ([[[x, ["Set", ["Map", integer, integer]]]], [], true],
         ["∀ (x : (Int → Option Int) → Bool),\n  True", ["x"]]),
        ([[[x, ["Set"]]], [], true], None),
        ([[[x, ["Map", integer]]], [], true], None),
        ([[[x, ["Vector"]]], [], true], None),
        ([[], [], ["Infix", "Bogus", true, true]], None),
    ]
    for (source, want), result in zip(cases, render((src for src, _ in cases), lean_path, work), strict=True):
        if want is None:
            if not isinstance(result, dict) or "error" not in result:
                raise ValueError(f"invalid or out-of-scope syntax printed: {source}")
        elif result != want:
            raise ValueError(f"incorrect statement in spelling or operand control: {result!r} vs {want!r}")
    print(f"Checked {len(cases)} statement, scope and constructor controls.", flush=True)


def rust_controls(harness, lean_path, work):
    path = work / "rust-controls.json"
    test = "native_proof::audit::statement_syntax::export_printer_controls"
    env = dict(os.environ, MAKOTO_AUDIT_TRACE=str(path))
    subprocess.run([harness, "--exact", test, "--ignored"], check=True, env=env)
    fixture = json.loads(path.read_bytes())
    positive, negative = fixture["goals"], fixture["unbound"]
    rows = [[bs, ps, c] for _, bs, ps, c, _, _ in positive]
    rows.extend([bs, ps, c] for _, bs, ps, c in negative)
    actual = render(rows, lean_path, work)
    for (goal, _, _, _, text, names), result in zip(positive, actual[:len(positive)], strict=True):
        if result != [text, names]:
            raise ValueError(f"Rust and the independent printer disagree on {goal}: {result!r}")
    for (goal, _, _, _), result in zip(negative, actual[len(positive):], strict=True):
        if result != {"error": "invalid Ukehi unbound occurrence"}:
            raise ValueError(f"expected an unbound occurrence in {goal}: {result!r}")
    print(f"Matched {len(positive)} compiled Rust constructor fixtures and {len(negative)} unbound refusals.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--package", type=Path)
    p.add_argument("--ofuda", type=Path)
    p.add_argument("--harness", type=Path)
    p.add_argument("--lean-path", type=Path, default=FORMAL / ".lake/build/lib/lean")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    if bool(args.package) != bool(args.ofuda) or not (args.package or args.controls):
        p.error("supply --controls or both --package and --ofuda")
    with tempfile.TemporaryDirectory(prefix="makoto-statement-syntax-") as tmp:
        work = Path(tmp)
        modules = args.lean_path.resolve()
        harness = (args.harness or identity.dag.lib_test_harness()).resolve(strict=True)
        if args.controls:
            controls(modules, work)
            rust_controls(harness, modules, work)
        if args.package:
            path = work / "syntax.json"
            env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)),
                       MAKOTO_AUDIT_TRACE=str(path))
            subprocess.run([harness, "--exact", OBSERVER, "--ignored"], env=env, check=True)
            audit(json.loads(path.read_bytes()), args.ofuda.resolve(strict=True), modules, work)


if __name__ == "__main__":
    main()
