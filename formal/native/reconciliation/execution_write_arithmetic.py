#!/usr/bin/env python3
"""Check all arithmetic terms and final integer writes in the guarded projection."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import dispatch_audit
import execution_replies as replies
import execution_writes as writes
import execution_writes_lean as gl

abi,check,read = replies.abi,replies.check,replies.read
HERE = Path(__file__).resolve().parent
REPORT = "edef02968e86beb577efef9e3106897291c505c5127cb44a0e0885691a4fb0da"
OPS = {"sub","mul","div","shl","add","signed"}


def parts(t):
    if isinstance(t,tuple) and t:
        yield t
        for x in t:
            yield from parts(x)


def fields(e):
    return sorted(set(t for t in parts(e) if t[0]=="field"))


def alternatives(t):
    start = t[2]
    if start[0]=="plain":
        init = [start[1]]
    elif start[0]=="pair":
        init = list(start[2:])
    else:
        init = [start[2],start[4],start[5]]
    return init + [v for _,v in t[3]]


class Symbolic(gl.Proof):
    def bind(self,x):
        if x[0]=="field":
            return f"(.num (↑x{self.vars.index(x)}.val))"
        return "("+self.emit(x)+")"

    def lemma(self,e,key):
        args,applied = [],[]
        self.vars = fields(e)
        for i,(_,lo,w) in enumerate(self.vars):
            args.append(f"(x{i} : Fin {2**w})")
            f = f"(slice ⟨{lo},{w},by decide,by decide⟩ s.word)"
            applied.append(f"⟨{f}.toNat, {f}.isLt⟩")
        if e[0]=="reply":
            check(e[1]=="second_shift_tuple" and len(e)==4,"integer helper")
            needed = " (h : Amounts s)"
            lines = [f"  simp only [checked,{key},eval,Bool.and_true,List.take_succ_cons,List.take_zero]",
                     "  exact h _ _"]
        elif not self.vars:
            check(e[0]=="num","closed integer form")
            needed = ""
            lines = [f"  exact (by decide : checked empty {key} = true)"]
        else:
            needed = ""
            lines = [f"  have all : ∀ {' '.join(args)}, checked empty {self.bind(e)} = true := by decide",
                     f"  exact all {' '.join(applied)}"]
        return [f"theorem fits_{key} (s : Frame){needed} : Narrow s {key} := by",
                "  apply conversion",*lines,f"#print axioms fits_{key}",""]


def program(traces,bindings):
    g = gl.Proof()
    for i,row in enumerate(traces):
        g.add(i,*row)
    arithmetic = {e for e in g.refs if e[0] in OPS}
    uses,positions = [],[]
    for k,i,j,x,y,index,needs,marks in bindings:
        trace = traces[index]
        if trace[1][0]=="integer":
            choices = [g.refs[v] for v in alternatives(trace)]
            check(len(choices)==len(marks),"wrong alternatives")
            uses.append([k,i,j,index,choices])
        if any(e in arithmetic for e in parts(trace)):
            positions.append([k,i,j])
    names = {key for *_,xs in uses for key in xs}
    values = [(e,key) for e,key in g.refs.items() if key in names or e in arithmetic]
    output = ["import ExecutionWriteArithmetic","namespace NiuePay.ExecutionWriteArithmetic",
              "open ExecutionOperands ExecutionWrites","set_option autoImplicit false",
              "set_option maxRecDepth 16384","set_option maxHeartbeats 6000000",""]
    for e,key in values:
        output.extend(Symbolic().lemma(e,key))
    keys = ", ".join(key for _,key in values)
    uses_proofs = ", ".join(f"fits_{key} s"+(" h" if e[0]=="reply" else "") for e,key in values)
    output.extend([
        "def terms : List Expr := ["+keys+"]",
        "def safe (s : Frame) : List Expr → Prop",
        "  | [] => True",
        "  | e::es => Narrow s e ∧ safe s es",
        "theorem together (s : Frame) (h : Amounts s) : safe s terms :=",
        "  ⟨"+uses_proofs+", trivial⟩",
        "theorem at_term (s : Frame) (e : Expr) (es : List Expr) (all : safe s es)",
        "    (member : e ∈ es) : Narrow s e := by",
        "  induction es with",
        "  | nil => simp at member",
        "  | cons x xs ih =>",
        "    rw [safe] at all",
        "    rcases List.mem_cons.mp member with rfl | later",
        "    · exact all.1",
        "    · exact ih all.2 later",
        "open ExecutionReplies",
        "theorem every (e : Expr) (member : e ∈ terms) (word : Nat) (passed : Bool) (fp : BitVec 64) :",
        "    Narrow (frame fromC word passed fp 0) e :=",
        "  at_term _ _ _ (together _ (supplied_amounts word passed fp)) member",
        "theorem excessive : checked empty (.num (2^63)) = false := by decide",
        "theorem bad_shift : checked empty (.bin .shl (.num 0) (.num 64)) = false := by decide",
        "theorem zero_divisor : checked empty (.bin .div (.num 1) (.num 0)) = false := by decide",
        "#print axioms together","#print axioms at_term","#print axioms every",
        "#print axioms excessive","#print axioms bad_shift","#print axioms zero_divisor",
        "end NiuePay.ExecutionWriteArithmetic",""])
    stats = dict(positions=len(uses),alternatives=sum(len(x[-1]) for x in uses),
                 arithmetic=Counter(e[0] for e in arithmetic),values=len(names),
                 with_arithmetic=len(positions),proved=len(values),
                 cases=sum(2**sum(f[2] for f in fields(e)) for e,_ in values if e[0]!="reply"))
    return stats,dict(uses=uses,positions=[r[:3] for r in uses],arithmetic=positions,
                      terms={key:e for e,key in values}),"\n".join(output)


def audit(packet,arm,root,guarded,helpers):
    report,parent = writes.dims.pinned(guarded,writes.REPORT)
    meta,extended = writes.dims.pinned(helpers,replies.REPORT)
    operands,_ = writes.dims.pinned(root/"execution-operands",writes.inventory.base.REPORT)
    runtime = writes.inventory.base.values.runtime(packet)
    check(meta["writes"]==writes.REPORT and report["model"]==meta["model"]==abi.dec.MODEL
          and runtime==operands["runtime"] and "mpz_mul_2exp(*rop, op1, mpz_get_ui(op2));"
          in runtime["functions"]["shl_int"],"wrong arithmetic runtime")
    traces = replies.freeze(json.loads(parent["traces.json"]))
    bindings = json.loads(parent["bindings.json"])
    elisions = [replies.freeze(x) for x,n in report["elisions"]]
    check(gl.Proof().output(traces,elisions).encode()==parent["ExecutionWritesRows.lean"]==
          extended["ExecutionWritesRows.lean"],"wrong expression identifiers")
    stats,products,rows = program(traces,bindings)
    check(stats["proved"]==93 and stats["positions"]==1378 and stats["alternatives"]==4840
          and sum(stats["arithmetic"].values())==26,"arithmetic domain")
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    gmp = set()
    for k,i,j,x,y,index,needs,marks in bindings:
        for value,mark in zip(alternatives(traces[index]),marks,strict=True):
            if value[0]=="shl" and value[1][0]=="signed":
                code = model[spans[k]].decode()
                line = writes.values.paths.prepare(code).splitlines()[mark[1]]
                check(line.startswith("shl_int("),"signed shift must use GMP")
                gmp.add((k,mark[1],line))
    check(len(gmp)==3,"signed shift sites")
    stats.update(model=abi.dec.MODEL,writes=writes.REPORT,replies=replies.REPORT,
                 operands=writes.inventory.base.REPORT,gmp=sorted(gmp),
                 controls=["excessive","bad_shift","zero_divisor"])
    files = {name[:-5]:text.decode() for name,text in extended.items() if name.endswith(".lean")}
    files["ExecutionWriteArithmetic"] = (HERE/"ExecutionWriteArithmetic.lean").read_text()
    files["ExecutionWriteArithmeticRows"] = rows
    return stats,products,files


def result(stats,products,files,logs):
    data = {k+".json":abi.serialize(body) for k,body in products.items()}
    data.update({k+".lean":v.encode() for k,v in files.items()})
    stats.update(logs=logs,audited=dispatch_audit.verified(files,logs),
                 files={k:sha256(v).hexdigest() for k,v in data.items()})
    data["report.json"] = abi.serialize(stats,pretty=True)
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","root","writes","replies"):
        cli.add_argument("--"+key,type=Path,required=True)
    cli.add_argument("--lean-bin",type=Path)
    dest = cli.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out",type=Path)
    dest.add_argument("--archive",type=Path)
    args = cli.parse_args()
    stats,products,files = audit(args.packet,args.arm,args.root,args.writes,args.replies)
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        check(args.lean_bin,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = dispatch_audit.replay(files,Path(stage)/"proof",args.lean_bin.resolve(),1)
    data = result(stats,products,files,logs)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest==REPORT,"changed arithmetic report "+digest)
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,raw in data.items():
            (args.out/name).write_bytes(raw)
    else:
        for name,raw in data.items():
            check(read(args.archive/name,16<<20)==raw,"changed "+name)
    print("Checked 4,840 integer writes and all 26 guarded arithmetic terms.",digest)


if __name__=="__main__":
    main()
