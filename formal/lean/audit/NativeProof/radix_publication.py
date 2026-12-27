"""Certify the actual Ukehi publication equation for every matched radix declaration."""

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
REPO = FORMAL.parents[1]

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


def selection(form, radix, head, src):
    if form == "power":
        return [f"theorem computed (r : Int) (h : 0 < r) (n : Nat) : {src} r n = r^n :=",
                f"  power_decl world {head} 0 1 body (by decide) recognized publication r h n"]
    if form == "width":
        return [f"def selected : SelectedWidth world {radix} :=",
                f"  ⟨{head},0,body,recognized,publication⟩"]
    if form == "shortest":
        return [f"def selected : SelectedShortest world {radix} :=",
                f"  ⟨{head},0,1,2,by decide,body,recognized,publication⟩"]
    return ["def selected : SelectedMarked world :=",
            f"  ⟨{head},0,1,2,3,4,5,by decide,body,recognized,publication⟩"]


def write_proofs(entries, swap_calls=False):
    if not entries:
        raise ValueError("the package has no admitted radix declarations")
    lines = ["import audit.NativeProof.RadixDeclaration", "import MakotoPkg.Defs", "import Lean",
             "", "namespace NativeProof.PublishedRadix", "open RadixSyntax",
             "set_option maxRecDepth 4096", "set_option linter.unusedSimpArgs false",
             "set_option linter.unusedVariables false", ""]
    calls, guards, proofs, names = [], [], [], []
    for no, entry in enumerate(entries):
        mod, name, form, radix, lists = (entry[k] for k in ("module","name","form","radix","lists"))
        if not IDENT.fullmatch(mod) or not IDENT.fullmatch(name):
            raise ValueError(f"unprintable qualified function {mod}::{name}")
        src = f"MakotoPkg.m_{mod}.sf_{name}"
        head = f'("{mod}", "{name}")'
        truth = form in ("marked","shortest")
        result = "p" if truth else "z"
        args = [f"x{i}" for i in range(len(lists))]
        cells = [(".ls " if s else ".z ")+a for s,a in zip(lists,args)]
        call_args = args.copy()
        if swap_calls and form == "power":
            call_args.reverse()
        calls.append(f"  | {head}, [{', '.join(cells)}] => .{result} ({src} {' '.join(call_args)})")
        offset = len(guards)
        for guard in entry["guards"]:
            env = [f"    let arg{i} := ρ.{'seqs' if s else 'ints'} {i}" for i,s in enumerate(lists)]
            guards.extend(["\n".join([f"  | {len(guards)} =>", *env, f"    .p ({guard})"])])
        body = re.sub(r"\(\.other (\d+)\)",lambda m:f"(.other {offset+int(m[1])})",entry["body"])
        kinds = ["list" if x else "int" for x in lists]
        ps = "["+", ".join(f"({i}, .{t})" for i,t in enumerate(kinds))+"]"
        kind = f"(.{form} {radix})" if form in ("width","shortest") else f".{form}"
        arg_text = " ".join(f"(ρ.{'seqs' if s else 'ints'} {i})" for i,s in enumerate(lists))
        names += [f"NativeProof.PublishedRadix.D{no}.{x}" for x in
                  ("recognized", "publication", "computed" if form == "power" else "selected")]
        proofs.extend([
            f"namespace D{no}", f"def body : E := {body}",
            f"theorem recognized : recognize {head} {ps} .{'prop' if truth else 'int'} body = some {kind} := by decide",
            f"theorem publication : Publishes world {head} {ps} body := by", "  intro ρ",
            f"  change V.{result} ({src} {arg_text}) = eval world ρ body",
            f"  rw [{src}.eq_1]",
            "  simp [body, eval, interp, world, calls, guards, ite_prop, ite_int]",
            "  all_goals repeat' first | split | apply congrArg V.p | apply congrArg V.z",
            "  all_goals simp_all <;> grind",
            *selection(form, radix, head, src),
            f"end D{no}", "",
        ])
    lines += ["noncomputable def calls : Head → List V → V", *calls, "  | _, _ => .z 0", "",
              "noncomputable def guards (n : Nat) (ρ : Env) : V := match n with",
              *guards, "  | _ => .p False", "", "noncomputable def world : World := ⟨calls,guards⟩",
              "", *proofs,
              "open Lean in", "run_cmd", "  for n in ["+",".join("`"+n for n in names)+"] do",
              "    for a in ← collectAxioms n do",
              "      unless #[`propext,`Classical.choice,`Quot.sound].contains a do",
              '        throwError "Unexpected assumption {a} in {n}"', "end NativeProof.PublishedRadix",""]
    return "\n".join(lines)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--package", required=True, type=Path)
    args.add_argument("--mutations", action="store_true",
                      help="require rejection of altered observations for a package with a power and a marked guard")
    options = args.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-radix-publish-") as tmp:
        root = Path(tmp)
        (root/"MakotoPkg").mkdir()
        defs, observed = root/"MakotoPkg/Defs.lean", root/"observed.json"
        subprocess.run(["sh", HERE / "norito_radix.sh", "--build-observer", root], check=True)
        binary = root / "radix-adapter"
        subprocess.run([binary, options.package.resolve(strict=True), defs, observed], cwd=REPO, check=True)
        entries = json.loads(observed.read_bytes())
        (root/"Publication.lean").write_text(write_proofs(entries))
        tools = {name:subprocess.check_output(["lake","env","which",name],cwd=FORMAL,text=True).strip()
                 for name in ("lean","leanchecker")}
        env = {**os.environ,"LEAN_PATH":os.pathsep.join((tmp,str(FORMAL/".lake/build/lib/lean")))}
        define = [tools["lean"], "-Dlinter.unusedVariables=false", "-o", "MakotoPkg/Defs.olean", "MakotoPkg/Defs.lean"]
        check = [tools["lean"], "-DwarningAsError=true", "-o", "Publication.olean", "Publication.lean"]
        subprocess.run(define, cwd=root, env=env, check=True)
        subprocess.run(check, cwd=root, env=env, check=True)
        subprocess.run([tools["leanchecker"], "Publication"], cwd=root, env=env, check=True)
        digest = hashlib.sha256(defs.read_bytes()).hexdigest()
        if options.mutations:
            power = next((e for e in entries if e["form"] == "power"), None)
            guard = next((i for i, e in enumerate(entries) if e["form"] == "marked" and e["guards"]), None)
            if power is None or guard is None:
                raise ValueError("controls require an admitted power and a marked predicate with extra conjuncts")
            changed = copy.deepcopy(entries)
            changed[guard]["guards"][0] = "False"
            original = defs.read_text()
            start = original.index(f"def m_{power['module']}.sf_{power['name']} (")
            stop = original.index("\ntermination_by ", start)
            altered, count = re.subn(r"\(0 : Int\)(?=[\s)]*$)", "(1 : Int)", original[start:stop])
            if count != 1:
                raise ValueError("the control requires an emitted integer-zero totalization default")
            cases = [
                ("swapped actual parameters", None, write_proofs(entries, swap_calls=True)),
                ("changed extra marked-domain predicate", None, write_proofs(changed)),
                ("changed emitted off-domain default", original[:start]+altered+original[stop:], write_proofs(entries)),
            ]
            for label, new_defs, candidate in cases:
                if new_defs is not None:
                    defs.write_text(new_defs)
                    subprocess.run(define, cwd=root, env=env, check=True)
                (root/"Publication.lean").write_text(candidate)
                result = subprocess.run(check, cwd=root, env=env, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                errors = [int(n) for n in re.findall(r"(?m)^Publication\.lean:(\d+):\d+: error", result.stdout)]
                lines = candidate.splitlines()
                def failing_theorem(line):
                    previous = [s for s in lines[:line] if re.match(r"^(def|theorem) ", s)]
                    return previous[-1].split()[1] if previous else ""
                failures = {failing_theorem(n) for n in errors}
                if result.returncode == 0 or "publication" not in failures or "recognized" in failures:
                    raise ValueError(f"expected {label} to fail only after recognition:\n{result.stdout}")
                print(f"Publication rejected {label} with the syntax classifier unchanged.")
        print(f"Checked publication under every binder valuation for {len(entries)} actual declarations "
              f"in sha256:{digest}")
        for entry in entries:
            print(f"  {entry['module']}::{entry['name']}  {entry['form']}")


if __name__ == "__main__":
    main()
