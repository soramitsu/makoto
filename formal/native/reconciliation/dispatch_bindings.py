"""Read all formal lists and link width-preserving loads to the real dispatch calls."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import dispatch_linked as link

audit = link.audit
check, digest, read = link.check, link.digest, link.read
HERE = Path(__file__).resolve().parent
FORMALS = "abd527e3a207b3ec5f12d48bada309f4259748971247875646b60fc309156c7d"
PIN = "a16ab37549ca19a900dddfbcbe506eaa23628e65785da0fbba5cc0199183498b"
HEADER = """
namespace NiuePay.Dispatch.Binding
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
"""
END = "\nend NiuePay.Dispatch.Binding\n"


def make(tables, entries):
    check(entries.keys() == {r.target for rows in tables.values() for r in rows}, "wrong formal list")
    out = {"DispatchBindings":(HERE/"DispatchBindings.lean").read_text()}
    def signature(r):
        params = ",".join(f'⟨"{s}","{c}",{n}⟩' for s,c,n in entries[r.target])
        return f'⟨"{r.target}",[{params}]⟩'
    imports, proof, select, branches = [], [], [], []
    for name, rows in tables.items():
        parts = []
        for i in range(0,max(1,len(rows)),128):
            k = name+"Part"+str(i//128)
            lines = ",\n  ".join(map(signature,rows[i:i+128]))
            out["Bind"+k] = f"""import DispatchBindings
import Dispatch{k}
{HEADER}
def signatures{k} : List Signature := [
  {lines}]

theorem ready{k} : Covers source{k} signatures{k} :=
  covers (by decide +kernel)

#print axioms ready{k}{END}"""
            parts.append(k)
            imports.append(f"import Bind{k}")
        expr = "ready"+parts[0]
        for k in parts[1:]:
            expr = f"(join {expr} ready{k})"
        proof.append("def list"+name+" := "+" ++ ".join("signatures"+k for k in parts))
        proof.append(f"theorem rows{name} : Covers source{name} list{name} := {expr}")
        select.append(f'  if g = "{name}" then list{name} else')
        branches.append(f"  refine byBranch (group rows{name} _ _ _) ?_")
    out["BindingProgram"] = "\n".join([*imports,"import DispatchProgram",HEADER,*proof,
        "\ndef catalog (g : String) : List Signature :=",*select,"  []",
        """
private theorem byBranch {p : Prop} [Decidable p] {a b : List Signature} {x y : Outcome}
    (l : Good a x) (r : Good b y) : Good (if p then a else b) (if p then x else y) := by
  by_cases t : p
  · rw [if_pos t,if_pos t]
    exact l
  · rw [if_neg t,if_neg t]
    exact r""",
        "\ntheorem selected (g : String) (w : Nat) (see : Int) :",
        "    Good (catalog g) (sourceGroup g w see) := by",
        "  unfold catalog sourceGroup",*branches,"  exact miss _ _ _","",
        """def candidates (isa : String) (w : Nat) : List Signature :=
  match select false isa w with
  | some g => catalog g
  | none => []

theorem prepared (c : Bool) (isa : String) (w : Nat) (see : Int) :
    Good (candidates isa w) (decode c isa w see) := by
  have h : decode c isa w see = decode false isa w see := by
    cases c with
    | false => rfl
    | true => exact decode_eq _ _ _
  rw [h]
  unfold candidates decode
  cases select false isa w with
  | none => exact miss _ _ _
  | some g => exact selected g w see

#print axioms selected
#print axioms prepared""",END])
    out["BindingStep"] = (HERE/"BindingStep.lean").read_text()
    return out


def extend(old, arm, select, formals):
    inputs = json.loads(read(arm/"compiler/linked/report.json",2<<20,link.PIN))
    files, identity = link.modules(arm/"dispatch",arm/"compiler/variant",select,
                                   arm/"compiler/pending")
    check(inputs["inputs"] == identity, "different linked proof")
    tables = audit.dispatch_source.read(old/"inputs/new/arm-v9.4-a")[0]
    names = json.loads(read(formals,2<<20,FORMALS))
    more = make(tables,names)
    check(not files.keys() & more.keys() and len(more)==47, "wrong additional modules")
    pins = dict(linked=link.PIN,formals=FORMALS,modules={k:digest(v.encode()) for k,v in more.items()})
    return files,more,pins,inputs


def result(pins, more, reports):
    check(more.keys()==reports.keys(),"missing binding reports")
    count=0
    for name,src in more.items():
        key="TopControl.Relation" if name=="BindingStep" else "Dispatch.Binding"
        expected=re.findall(r"^#print axioms ([\w.]+)$",src,re.M)
        lines=reports[name].strip().splitlines()
        check(len(lines)==len(expected)>0,"different theorem inventory "+name)
        for raw,decl in zip(lines,expected,strict=True):
            head=f"'NiuePay.{key}.{decl}' "
            check(raw.startswith(head),"wrong theorem "+decl)
            ax=raw[len(head):]
            if ax!="does not depend on any axioms":
                match=re.fullmatch(r"depends on axioms: \[([^]]+)\]",ax)
                check(match and set(match[1].split(", "))<={"propext","Quot.sound","Classical.choice"},
                      "unexpected axiom "+decl)
            count+=1
    check(count==52,"different count")
    return dict(inputs=pins,outputs=reports,claims=count)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("packet","arm","selection","formals"):
        p.add_argument("--"+k,type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    args=p.parse_args()
    files,more,pins,base=extend(args.packet,args.arm,args.selection,args.formals)
    if args.archive:
        report=json.loads(read(args.archive/"report.json",1<<20,PIN))
        check(result(pins,more,report["outputs"])==report,"changed binding evidence")
        print("Matched 47 modules and 52 extra declarations against the linked dispatch. No Lean execution.")
        return
    check(args.lean_bin,"supply --lean-bin")
    with TemporaryDirectory(prefix="bind-replay-") as tmp:
        logs=audit.replay(files|more,Path(tmp).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
    check({k:logs[k] for k in files}==base["outputs"],"different base proof results")
    report=result(pins,more,{k:logs[k] for k in more})
    raw=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    args.out.mkdir()
    (args.out/"report.json").write_bytes(raw)
    print("Completed 134 modules.",digest(raw))


if __name__=="__main__":
    main()
