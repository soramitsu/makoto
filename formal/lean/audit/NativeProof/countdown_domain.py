"""Check the signed payload::groups domain, recursive argument and total defining equations."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import mixed_statement
import receipt_identity as identity

HERE = Path(__file__).resolve().parent
GOAL = "payload::groups#d.termination.1"


def declaration(definitions):
    blocks = [block for block in definitions.split("\n\n") if block.startswith("def m_payload.sf_groups ")]
    definition, = blocks
    header, body, measure, tactic = definition.splitlines()
    if (header != "def m_payload.sf_groups (x0_value : Int) : Int :=" or not body.startswith("  if ")
            or measure != "termination_by (x0_value + (1 : Int)).toNat"
            or tactic != "decreasing_by makoto_decreasing"):
        raise ValueError("unexpected recursive declaration signature, measure or termination proof")
    return definition


def module(inventory):
    selected = inventory["selected"]
    if (selected["premises"] != 2 or selected["names"] != ["x0_value"]
            or selected["spellings"] != selected["names"]
            or selected["statement"] != dict(inventory["statements"])[GOAL]):
        raise ValueError("the selected original obligation differs from its inventory")
    (binder, carrier), = selected["binders"]
    if type(binder) is not int or binder < 0 or carrier != "Int":
        raise ValueError("expected a single integer binder")
    names = {binder: "x0_value"}
    domain, branch = selected["rawPremises"]
    match branch:
        case ["Not", inner]:
            condition = mixed_statement.term(inner, names)
        case _:
            raise ValueError("the recursive branch requires a negated guard")
    match selected["claim"]:
        case ["Infix", "And", _, ["Infix", "Lt", argument, _]]:
            pass
        case _:
            raise ValueError("expected the source conjunctive termination judgment")
    first = mixed_statement.term(domain, names)
    claim = mixed_statement.term(selected["claim"], names)
    expected = (f"∀ (x0_value : Int),\n  (h1 : {first.text}) →\n"
                f"  (h2 : ¬{condition.operand()}) →\n  {claim.text}")
    if expected != selected["statement"]:
        raise ValueError("signed Ukehi statement and raw syntax differ")
    fields = {"DEFINITION": declaration(inventory["definitions"]), "ID": str(binder),
              "DOMAIN": first.lean, "BRANCH": f"(.unary .notP {condition.lean})",
              "ARGUMENT": mixed_statement.term(argument, names).lean, "CLAIM": claim.lean,
              "STATEMENT": expected}
    template = (HERE / "CountdownDomainRelease.lean.in").read_text()
    return re.sub(r"@([A-Z]+)@", lambda m: fields[m[1]], template)


def change(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected exactly one mutation site for {old}")
    return source.replace(old, new)


def check(lean_bin, lean_path, work, name, source, refusal=None):
    (work / f"{name}.lean").write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(lean_path),
                                                      str(identity.dag.FORMAL / ".lake/build/lib/lean")]))
    run = subprocess.run([lean_bin / "lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                         env=env, cwd=work, text=True, capture_output=True)
    output = run.stdout + run.stderr
    if refusal:
        if run.returncode == 0 or refusal not in output:
            raise ValueError(f"expected {name} refusal {refusal!r}:\n{output}")
    else:
        if run.returncode:
            raise RuntimeError(output)
        subprocess.run([lean_bin / "leanchecker", name], env=env, cwd=work, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True, help="matching native Ofuda")
    parser.add_argument("--harness", type=Path, help="kamotsu lib test executable")
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL / ".lake/build/lib/lean")
    args = parser.parse_args()
    harness = (args.harness or identity.dag.lib_test_harness()).resolve(strict=True)
    lean_bin = args.lean_bin or Path(subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=identity.dag.FORMAL, text=True).strip()).parent
    archive = args.archive.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-countdown-domain-") as tmp:
        work = Path(tmp).resolve()
        trace = work / "inventory.json"
        env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)),
                   MAKOTO_AUDIT_GOAL=GOAL, MAKOTO_AUDIT_TRACE=str(trace))
        subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], env=env, check=True)
        inventory = json.loads(trace.read_bytes())
        ofuda = json.loads(archive.read_bytes())
        evidence = archive.with_suffix(".evidence")
        count = identity.check(ofuda, inventory, lambda key: (evidence / key).read_bytes())
        source = module(inventory)
        args_for_check = (lean_bin.resolve(), args.lean_path.resolve(), work)
        check(*args_for_check, "Groups", source)
        check(*args_for_check, "Unmoved", change(source, "sf_groups (x0_value / (128 : Int))",
                                                  "sf_groups (x0_value / (1 : Int))"),
              "makoto_decreasing could not establish a raw source decrease")
        check(*args_for_check, "ChangedReturn", change(source, "else ((1 : Int) +", "else ((2 : Int) +"),
              "unsolved goals")
        check(*args_for_check, "ChangedDefault", change(source, "else (0 : Int)\n", "else (1 : Int)\n"),
              "unsolved goals")
        print(f"Checked {GOAL} for all integers against {count} released goals and the emitted declaration. "
              "The nondecreasing argument, changed recursive result and changed default were refused.")


if __name__ == "__main__":
    main()
