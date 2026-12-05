"""Compare the declaration prefix of translate with its checked binder-table model."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = HERE.parents[3]
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"

CHANGES = [
    ("goal.binders.len() > MAX_BINDERS", "goal.binders.len() >= MAX_BINDERS"),
    ("goal.hyps.len() > MAX_HYPS", "goal.hyps.len() >= MAX_HYPS"),
    ("goal.binders.len().min(MAX_VARS) + 1", "goal.binders.len().min(MAX_VARS) + 2"),
    ("ctx.bound.insert(binder.bv.id, (i, sort)).is_some()", "ctx.bound.insert(binder.bv.id, (i, sort)).is_some() && false"),
    ("goal.binders.iter().enumerate()", "goal.binders.iter().rev().enumerate()"),
    ("Carrier::Prop => Sort::Prop", "Carrier::Prop => Sort::Bool"),
]

LEAN = """
import audit.NativeProof.MixedDeclarations
open NativeProof.BinderRead NativeProof.MixedDeclarations
private def tag : Kind → Nat | .int => 0 | .bool => 1 | .prop => 2 | .list n => n+3 | .other => 7
private def carrier (k : Nat) : Kind :=
  match k with | 0 => .int | 1 => .bool | 2 => .prop | 3 => .list 0 | 4 => .list 1
               | 5 => .list 2 | 6 => .list 3 | _ => .other
private def observe (ids tags : List Nat) (h : Nat) : IO Unit := do
  let ds := ids.zip (tags.map carrier)
  match NativeProof.MixedDeclarations.initialize ds h with
  | none => IO.println "refused"
  | some table =>
    let probes := if ids.length < 16 then ids else [ids[0]!,ids[ids.length/2]!,ids.getLast!]
    let cells := (probes ++ [1000000]).map fun id =>
      match table id with | none => "-" | some (p,t) => s!"{p}/{tag t}"
    IO.println s!"{min ds.length maxVars + 1}:{String.intercalate "," cells}"
def main : IO Unit := do
  observe [9,81,7,51,3,5,0,44,108,1] (List.range 10) 0
  observe [5,1,5] [0,1,2] 0
  observe [2,2] [7,8] 0
  observe [] [] 128
  observe [] [] 129
  for (n,h) in [(1,127),(63,128),(64,128),(65,128),(4095,128),(4096,128),(4097,128),(4096,129)] do
    observe ((List.range n).reverse.map (fun i => 7*i+4)) ((List.range n).map (·%10)) h
"""


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mutations", action="store_true")
    args = cli.parse_args()
    src = LOWER.read_text()
    prefix = src[:src.index("fn directions(")].replace("//!", "//")
    start = src.index("    if goal.binders.len() > MAX_BINDERS", src.index("fn translate(goal:"))
    end = src.index("    // The conclusion must translate", start)
    production = src[start:end]
    variants = [production]
    for old, new in CHANGES if args.mutations else []:
        if production.count(old) != 1:
            raise ValueError(f"review declaration mutation site {old}")
        variants.append(production.replace(old,new))
    observer = (HERE/"mixed_declarations.rs").read_text()
    units = [f"mod m{i} {{\n{prefix}\nfn extracted(goal: &Goal) -> Result<Lowering<'_>> {{\n{body}\nOk(ctx)\n}}\n{observer}\n}}"
             for i,body in enumerate(variants)]
    cargo = subprocess.check_output(["cargo","build","--locked","--offline","-p","ukehi","--message-format=json"],
                                    cwd=ROOT,text=True)
    libraries = {m["target"]["name"]: Path(f) for line in cargo.splitlines()
                 if (m := json.loads(line))["reason"] == "compiler-artifact"
                 for f in m["filenames"] if f.endswith(".rlib")}
    with tempfile.TemporaryDirectory(prefix="makoto-declarations-") as tmp:
        area = Path(tmp)
        main_fn = "fn main(){\n" + "\n".join(f"m{i}::cases();" for i in range(len(variants))) + "\n}"
        (area/"observe.rs").write_text("#![allow(unused_imports, dead_code)]\n"+"\n".join(units)+main_fn)
        exe = area/"observe"
        subprocess.run(["rustc","--edition=2021","-Dwarnings",area/"observe.rs","--extern",
                        f"ukehi={libraries['ukehi']}","-L",f"dependency={libraries['makoto_base'].parent}",
                        "-o",exe],check=True)
        observed = subprocess.check_output([exe],text=True).splitlines()
        (area/"Observed.lean").write_text(LEAN)
        lean = subprocess.check_output(["lake","env","which","lean"],cwd=FORMAL,text=True).strip()
        paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=FORMAL,text=True).strip()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None,[os.getenv("LEAN_PATH"),paths])))
        expected = subprocess.check_output([lean,"-DwarningAsError=true","--run",area/"Observed.lean"],
                                           cwd=FORMAL,env=env,text=True).splitlines()
    if len(expected) != 13 or len(observed) != len(variants)*len(expected):
        raise ValueError("incomplete declaration observations")
    for i in range(len(variants)):
        chunk = observed[i*len(expected):(i+1)*len(expected)]
        if (chunk == expected) != (i == 0):
            raise ValueError(f"unexpected result comparing variant {i}: {chunk} versus {expected}")
    print(f"Matched {len(expected)} declaration tables and limits, distinguished {len(variants)-1} mutations.")


if __name__ == "__main__":
    main()
