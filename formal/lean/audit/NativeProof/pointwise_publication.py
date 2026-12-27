"""Check the actual mixing specification bodies for all arguments against their Ukehi declarations."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
REPO = FORMAL.parents[1]

HEADER = """import MakotoPkg.Defs
import audit.NativeProof.PointwiseCopy
import Lean

open Lean in
def checkMapAxioms (n : Name) : Elab.Command.CommandElabM Unit := do
  for a in ← collectAxioms n do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "disallowed assumption {a} in {n}"

namespace MapPublication
open NativeProof.PointwiseIds
inductive Val where | number (x : Int) | width (x : Nat) | flag (x : Bool) | truth (b : Bool) | fn (n : Nat) | bad
  deriving DecidableEq
def op : Nat → Val → Val → Val
  | 0,.number x,.number y => .number (x+y)
  | 1,.number x,.number y => .number (x*y)
  | 2,.number x,.number y => .number (x/y)
  | 3,.number x,.number y => .number (x%y)
  | 4,.number x,.number y => .truth (decide (x<y))
  | 5,.number x,.number y => .truth (decide (x≤y))
  | 6,.truth x,.truth y => .truth (x && y)
  | 7,.number x,.number y => .number (x-y)
  | 8,.number x,.number y => .truth (decide (x=y))
  | _,_,_ => .bad
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
OPS = ["add", "mul", "div", "mod", "lt", "le", "and", "sub", "eq"]


def fixture(where, pair):
    path = REPO / "examples/norito/benchmark/parallel.py"
    spec = importlib.util.spec_from_file_location("makoto_map_benchmark", path)
    benchmark = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(benchmark)
    class Ready(Exception):
        pass
    def after_source(command, **opts):
        if command != ["capture", "emit-core"] or opts["cwd"] != where:
            raise ValueError("benchmark source generator changed")
        raise Ready
    where.mkdir()
    with patch.object(benchmark, "run", after_source):
        try:
            benchmark.benchmark(where, "capture", 1, 1, pair, prove_result=True)
        except Ready:
            return
    raise ValueError("benchmark did not produce its source")


class Publication:
    def __init__(self, entries):
        self.entries = entries
        self.functions = {(e["module"],e["name"]):i+2 for i,e in enumerate(entries)}
        self.atoms = {}

    def atom(self, term):
        key = self.atoms.setdefault(term,len(self.atoms))
        return f"(.atom {key})"

    def app(self, head, args):
        xs = ".nil"
        for x in reversed(args):
            xs = f"(.cons {x} {xs})"
        return f"(.app {head} {xs})"

    def tree(self, t):
        head, *args = t
        if head == "var": return f"(.var {int(args[0])})"
        if head in ("int","nat"):
            num = int(args[0])
            if head=="nat" and num<0: raise ValueError("negative natural")
            return self.atom(f".{'number' if head=='int' else 'width'} ({num})")
        if head in ("bool","prop"):
            if type(args[0]) is not bool: raise ValueError("invalid Boolean literal")
            return self.atom(f".{'flag' if head=='bool' else 'truth'} {str(args[0]).lower()}")
        if head == "bxor": return self.atom(".fn 0")
        if head == "function": return self.atom(f".fn {self.functions[tuple(args)]}")
        if head == "op":
            op,l,r=args
            return f"(.op {OPS.index(op)} {self.tree(l)} {self.tree(r)})"
        if head == "app": return self.app(self.tree(args[0]),[self.tree(x) for x in args[1]])
        if head == "ite": return self.app(self.atom(".fn 1"),[self.tree(x) for x in args])
        raise ValueError("unsupported observed head "+head)

    def build(self):
        trees = [self.tree(r["body"]) for r in self.entries]
        output = [HEADER, "def atom : Nat → Val",*[f"  | {idx} => {a}" for a,idx in self.atoms.items()],
                  "  | _ => .bad", "def apply : Val → List Val → Val",
                  "  | .fn 0,[.width w,.flag s,.number x,.number y] => .number (Makoto.bxor w s x y)",
                  "  | .fn 1,[.truth c,a,b] => if c then a else b"]
        theorems = []
        for e,tree in zip(self.entries,trees,strict=True):
            mod,name=e["module"],e["name"]
            if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*",x) for x in (mod,name)):
                raise ValueError("unsupported qualified name")
            lean=f"MakotoPkg.m_{mod}.sf_{name}"
            args=[f"p{i}" for i in range(e["arity"])]
            if len(args) not in (1,2): raise ValueError("expected scalar or binary declaration")
            formals=" ".join(args)
            env="(fun | "+ " | ".join(f"{i} => .number {p}" for i,p in enumerate(args))+" | _ => .bad)"
            tag=self.functions[(mod,name)]
            output.append(f"  | .fn {tag},[{','.join('.number '+a for a in args)}] => .number ({lean} {formals})")
            theorems.extend([f"def observed_{name} : E := {tree}",
                f"def value_{name} ({formals} : Int) := eval world {env} observed_{name}",
                f"theorem declaration_{name} ({formals} : Int) : value_{name} {formals} = .number ({lean} {formals}) := by",
                ("  rfl" if name != "guarded" else
                 f"  conv => rhs; rw [{lean}.eq_1]\n  simp only [value_{name},observed_{name},eval,evalArgs,world,atom,op,apply]\n  split <;> split <;> simp_all <;> (intro impossible; omega)"),
                f"run_cmd checkMapAxioms `MapPublication.declaration_{name}"])
            if name != "guarded":
                declared=" ".join(f"(a{i} : ρ {i} = .number {v})" for i,v in enumerate(args))
                facts=",".join(f"a{i}" for i in range(len(args)))
                theorems += [f"theorem checked_{name} (tab : Table Val) (ok : NativeProof.Descent.Symbols.Sound (meaning world) tab)",
                    f"    (ids : IDs) (ρ : Nat → Val) (fit : Fits tab ids ρ) ({formals} : Int) {declared}",
                    f"    (i : Nat) (readId : read tab.lookup ids observed_{name} = some i) :",
                    f"    tab.values[i]? = some (.number ({lean} {formals})) := by",
                    f"  apply Eq.trans (read_sound world tab ok ids ρ fit observed_{name} i readId) (congrArg some ?_)",
                    f"  apply Eq.trans _ (declaration_{name} {formals})",
                    f"  simp only [value_{name},observed_{name},eval,evalArgs,{facts}]",
                    f"run_cmd checkMapAxioms `MapPublication.checked_{name}"]
        output += ["  | _,_ => .bad", "def world : World Val := ⟨atom,op,apply,.bad,.bad⟩",*theorems]
        if all(("main",s) in self.functions for s in ("mix_word","mix_round")):
            output += ["def observedRound (n : Int) : Int := match value_mix_round n with | .number x => x | _ => 0",
                "theorem four_rounds (x mask : Int) : value_mix_word x mask =",
                "    .number (observedRound (observedRound (observedRound (observedRound (Makoto.bxor 64 false x mask))))) := by",
                "  simp only [observedRound, declaration_mix_round, declaration_mix_word, MakotoPkg.m_main.sf_mix_word]",
                "run_cmd checkMapAxioms `MapPublication.four_rounds"]
        output += ["end MapPublication",""]
        return "\n".join(output)


def controls(case, definitions, proof, folder, compile, lean, env):
    # Use the original reified AST with separately recompiled declarations.
    # Each altered body must also give a concrete, kernel-checked inequality.
    original=definitions.read_text()
    gap=proof.index("def observed_")
    originals=proof[:gap] + "\n".join(
        line for line in proof[gap:].splitlines()
        if line.startswith(("def observed_", "def value_")))
    if case in ("scalar","pair"):
        tests=[("multiplier", "mix_round", "13787848793156543929", "13787848793156543927", [3]),
               ("one_round", "mix_word", "MakotoPkg.m_main.sf_mix_round (", "(", [3,5])]
    else:
        tests=[("guard","guarded","(11 : Int)","(12 : Int)",[3,11]),
               ("default","guarded","(0 : Int)","(1 : Int)",[3,20])]
    for label,name,find,replace,witness in tests:
        anchor=original.index(f"def m_main.sf_{name} ")
        end=original.index("\n\n",anchor)
        body=original[anchor:end]
        if find not in body: raise ValueError("no mutation site in "+body)
        if label=="default":
            pos=body.rindex(find)
            body=body[:pos]+body[pos:].replace(find,replace,1)
        else:
            body=body.replace(find,replace,1)
        definitions.write_text(original[:anchor]+body+original[end:])
        compile("MakotoPkg/Defs")
        bad=" ".join(map(str,witness))
        ref=f"MakotoPkg.m_main.sf_{name}"
        claim=f"theorem inequality : value_{name} {bad} ≠ .number ({ref} {bad}) := by decide +kernel"
        (folder/"Counterexample.lean").write_text(originals+"\n"+claim+
             "\nrun_cmd checkMapAxioms `MapPublication.inequality\nend MapPublication\n")
        compile("Counterexample")
        # Check the ordinary publication theorem no longer passes on this source.
        fail=subprocess.run([lean,"-DwarningAsError=true","Publication.lean"],
                            cwd=folder,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if not fail.returncode or not re.search(r"Publication.lean:\d+:\d+: error",fail.stdout):
            raise ValueError("publication check did not reject "+label+": "+fail.stdout)
        print(case,label,"rejected; kernel confirmed differing output on",witness,flush=True)
    definitions.write_text(original)
    compile("MakotoPkg/Defs")
    compile("Publication")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mutations",action="store_true")
    cli.add_argument("--observer",type=Path,help="prebuilt audit observer linked against the chosen toolchain")
    cli.add_argument("--case",choices=["scalar","pair","guarded"],action="append")
    cli.add_argument("--keep",type=Path,help="retain the generated packages, theorems and decoded bodies in a new directory")
    opts=cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="pointwise-decls-") as scratch:
        root=opts.keep.resolve() if opts.keep else Path(scratch)
        if opts.keep: root.mkdir(parents=True)
        if opts.observer:
            observer = opts.observer.resolve(strict=True)
        else:
            subprocess.run(["sh", HERE / "compile_observer.sh", root, HERE / "pointwise_publication.rs", "observer"], check=True)
            observer = root / "observer"
        tools={n:subprocess.check_output(["lake","env","which",n],cwd=FORMAL,text=True).strip() for n in ("lean","leanchecker")}
        for case in opts.case or ("scalar","pair","guarded"):
            folder=root/case
            folder.mkdir()
            source=folder/"package"
            if case != "guarded":
                fixture(source,case=="pair")
            else:
                (source/"src").mkdir(parents=True)
                (source/"Kamotsu.toml").write_text('[package]\nname = "scope_test"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.1.0"\n')
                path=source/"src/main.mkt"
                path.write_text("""spec fn guarded(word: int, seed: int) -> int
    requires 0 <= seed && seed < 11
    decreases seed
{ if seed <= 0 { let bumped = word + 1; bumped } else { guarded(word, seed - 1) } }
fn main() {}
""")
            (folder/"MakotoPkg").mkdir()
            definitions=folder/"MakotoPkg/Defs.lean"
            inventory=folder/"observed.json"
            subprocess.run([observer,source,definitions,inventory],check=True)
            entries=json.loads(inventory.read_text())
            names={r["name"] for r in entries}
            if names != ({"guarded"} if case=="guarded" else {"mix_round","mix_word"}):
                raise ValueError("unexpected spec inventory")
            env={**os.environ,"LEAN_PATH":os.pathsep.join([str(folder),str(FORMAL/".lake/build/lib/lean")])}
            def compile(name):
                subprocess.run([tools["lean"],"-DwarningAsError=true","-Dlinter.unusedVariables=false","-o",name+".olean",name+".lean"],cwd=folder,env=env,check=True)
                subprocess.run([tools["leanchecker"],name.replace("/",".")],cwd=folder,env=env,check=True)
            compile("MakotoPkg/Defs")
            proof=Publication(entries).build()
            (folder/"Publication.lean").write_text(proof)
            compile("Publication")
            print(case, "checked all-input equations for", sorted(names), "definitions SHA-256", hashlib.sha256(definitions.read_bytes()).hexdigest(),flush=True)
            if opts.mutations: controls(case, definitions, proof, folder, compile, tools["lean"], env)


if __name__=="__main__":
    main()
