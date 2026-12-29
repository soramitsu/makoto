#!/usr/bin/env python3
"""Supply five-bit lowest-set-bit and T16 instruction-set premises at concrete sites."""
from collections import Counter
import json
from pathlib import Path
import re

import inner_replies as replies
import operand_proofs as proof
import scalar_guards
import scalar_trials
import thumb_gate
import top_control as top
import top_variant
from open_operands import abi,dims,check,read

REPORT = "f64506529eae7c962dbe36e6c44b203b6abc4a274251214c271fffcdda3bae1d"
FALSE = ["encoding ⟨false,true,0⟩ false = 2",
         "encoding ⟨true,true,59392⟩ true = 2",
         "encoding ⟨true,false,0⟩ true = 2",
         "low true 0 = 0","low false 16 = 3"]


def program(selected):
    lines = ["import InnerPrimitive","import InnerGuardedRows","namespace NiuePay.InnerPrimitive",
             "open OperandMachine OperandSites InnerPaths","set_option autoImplicit false",
             "set_option maxRecDepth 65536","set_option maxHeartbeats 32000000",
             "noncomputable section"]
    names = []
    for idx,(_,_,_,p,key,no,mode) in enumerate(selected):
        name = "p"+str(idx)
        names.append(name)
        if key=="guarded":
            kind = ".lowest" if mode=="imm5" else ".thumb"
            body = f"guarded InnerGuarded.q{no} {kind} rfl"
        else:
            fn,ns = {"builtin":("builtin","InnerBuiltin"),"replies":("reply","InnerReplies")}[key]
            body = f"{fn} ⟨{p},by decide⟩ {ns}.q{no} rfl (by rfl)"
        lines.append(f"def {name} : Witness := {body}")
    lines.append("def inventory := ["+",".join(names)+"]")
    lines.append("""theorem count : inventory.length = 36 := by rfl
theorem scans : inventory.countP (fun x => match x.reason with
    | .lowest => true | .thumb => false) = 12 := by decide +kernel

theorem available {σ : Type} (x : Witness) (_member : x ∈ inventory)
    (m : Machine σ) (s t : Store σ) (r : Registers) (f : Fetch)
    (word : m.lengths.word = r.word.toNat)
    (ok : source (concrete m false) x.code.early s = .ok t)
    (entry : pre r f x.reason) (yes : passed x.site r = true) :
    ∃ vs, vs.length = x.site.program.2.length ∧ ∀ c,
      evaluate x.site r (x.valid m false s t r f word ok entry) c = some (.invoke vs) :=
  (reached _ _ (x.valid m false s t r f word ok entry) yes).1

#print axioms count
#print axioms scans
#print axioms available
end
end NiuePay.InnerPrimitive
""")
    return "\n".join(lines)


USING = """function UsingAArch32 () = {
    let aarch32 : bool = PSTATE.nRW == 0b1;
    if not_bool(HaveAArch32()) then {
        assert(not_bool(aarch32))
    };
    if not_bool(HaveAArch64()) then {
        assert(aarch32)
    };
    return(aarch32)
}"""
HAVE = """function HaveAArch64 () = {
    return(((IsFeatureImplemented(FEAT_AA64EL0) | IsFeatureImplemented(FEAT_AA64EL1)) | IsFeatureImplemented(FEAT_AA64EL2)) | IsFeatureImplemented(FEAT_AA64EL3))
}"""
USING_C = """bool zUsingAArch32(unit zgsz31) {
  __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
  bool zcbz31;
  { uint64_t zgaz31; zgaz31=zPSTATE.znRW; zcbz31=(zgaz31==UINT64_C(0b1)); }
  { bool zgaz32; zgaz32=not(true); unit zgsz32;
    if(zgaz32){ bool zgaz33; zgaz33=not(zcbz31);
      zgsz32=sail_assert(zgaz33,"src/v8_base.sail:4029.32-4029.33");
    } else { zgsz32=UNIT; }
  }
  { bool zgaz34; { bool zgaz35; zgaz35=zHaveAArch64(UNIT); zgaz34=not(zgaz35); }
    unit zgsz33;
    if(zgaz34){ zgsz33=sail_assert(zcbz31,"src/v8_base.sail:4032.22-4032.23"); }
    else { zgsz33=UNIT; }
  }
  goto cleanup_1; goto end_cleanup_2;
  cleanup_1:; goto end_function_3; end_cleanup_2:; end_function_3:;
  return zcbz31;
  end_block_exception_4:; return false;
}"""


def route(fetch,model,spans):
    programs,bridges = {},{}
    for k in ("__InstructionExecute","__FetchInstr","__DecodeExecute","__TryDecodeExecute","ExecuteT16"):
        a = top.lower(k,top.source(fetch,k),False)[0]
        b = top_variant.live.lower(k,model[spans["z"+k]].decode())[0]
        if k=="__InstructionExecute":
            bridges = dict(sail=thumb_gate.links(a),generated=thumb_gate.links(b))
        else:
            check(a==b,"routing changed "+k)
            programs[k] = a
    def paths(t,decisions=(),calls=()):
        if t[0]=="ret":
            return [(decisions,calls,t[1:])]
        if t[0]=="call":
            return paths(t[3],decisions,calls+(t[1:3],))+paths(t[4],decisions,calls+(t[1:3],))
        if t[0]=="test":
            return paths(t[2],decisions+((t[1],True),),calls)+paths(t[3],decisions+((t[1],False),),calls)
        check(t[0] in ("raise","outside"),"other route")
        return []
    results = paths(programs["__FetchInstr"])
    check(sorted(r[0] for _,_,r in results)==[("lit",i) for i in range(4)],"fetch alternatives")
    (guards,edges,out), = [x for x in results if x[2][0]==("lit",2)]
    check(guards==((("eq",("reg","nrw"),("lit",0)),False),
                   (("eq",("reg","thumb"),("lit",1)),True),
                   (("lt",("slice",5,11,("answer",4,0)),("lit",29)),True))
          and edges[4][0]=="AArch32_MemSingle_read" and edges[4][1][1]==("lit",2)
          and out[1]==("cat",("lit",0),("answer",4,0)),"T16 fetch")
    retries = paths(programs["__DecodeExecute"])
    attempt = ("__TryDecodeExecute",(("arg",0),("arg",1)))
    check([e for _,e,_ in retries]==[(attempt,),(attempt,attempt)],"retry arguments")
    (g,c,_), = [p for p in paths(programs["__TryDecodeExecute"]) if p[1][0][0]=="ExecuteT16"]
    check(g==tuple((("eq",("arg",0),("lit",i)),i==2) for i in range(3))
          and c==(("ExecuteT16",(("slice",16,0,("arg",1)),)),),"T16 dispatch")
    check(paths(programs["ExecuteT16"])[0][1]==(("__DecodeT16",(("reg","pc"),("arg",0))),),
          "wrong dispatch")
    return dict(programs=programs,bridges=bridges)


def audit(a):
    _,raw = dims.pinned(a.replies,replies.REPORT)
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    parts = {"replies":json.loads(raw["covered.json"])}
    parents = dict(replies=replies.REPORT,trials=scalar_trials.REPORT,paths=replies.paths.REPORT,
                   guarded=proof.STAGES["guarded"]["report"],builtin=proof.STAGES["builtin"]["report"])
    for key,doc in (("paths","events"),("guarded","guards"),("builtin","covered")):
        _,other = dims.pinned(getattr(a,key),parents[key])
        check(all(files[n[:-5]].encode()==v for n,v in other.items() if n.endswith(".lean")),"parent")
        parts[key] = json.loads(other[doc+".json"])
    trial,td = dims.pinned(a.operands/"trials",parents["trials"])
    expected,scans,runs,_ = scalar_trials.answers()
    scalar_trials.compare(td["observed.bin"],expected)
    for k,src in scalar_trials.modules(scans,runs).items():
        check(files.setdefault(k,src)==src and src.encode()==td[k+".lean"],"scan proof")
    driver,ids = scalar_trials.harness(a.packet,a.arm,a.root)
    check(ids==trial["bodies"] and driver==td["scalar.c"],"trial harness")
    _,bindings = dims.pinned(a.arm/"compiler/formals",abi.dec.REPORT)
    bound = json.loads(bindings["bindings.json"])
    tree = a.packet/"inputs/new/arm-v9.4-a"
    sources = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(sources)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    check(all(sources["src/v8_base.sail"].count(body)==1 for body in (USING,HAVE)),"source modes")
    abi.census.correspond(USING_C.encode(),model[spans["zUsingAArch32"]])
    modes = read(Path(__file__).resolve().parent/"register_paths/modes.json",1<<20)
    proof.run_checker("reconciliation/register_paths",["a64"],[modes,model[spans["zHaveAArch64"]]])
    projection = route(sources["src/fetch.sail"],model,spans)
    records = json.loads(raw["partition.json"])
    selected = [[n,*v] for n,v in enumerate(records) if v[-1] in ("it","imm5")]
    groups = {}
    for n,k,i,p,part,q,m in selected:
        row = parts[part][q]
        check(row[:5]==[k,i,n,p,m] and list(parts["paths"])[row[6]]==k,"ticket link")
        b = bound[k]
        target,actuals,s = bodies[k]
        code = model[spans[k]].decode()
        if m=="it":
            check(b["group"]=="T16" and row[5] and actuals[i].count("setflags")==1 and
                  s.count("let setflags : bool = not_bool(InITBlock());")==1 and
                  code.count("zInITBlock(")==1 and
                  re.search(r"(\w+) = zInITBlock\(UNIT\);\s+zsetflags = not\(\1\);",code),"IT use")
        else:
            check(b["group"]=="A64_DataProcFPSIMD" and not row[5] and
                  b["slices"][abi.head(code,k)[0].split(", ").index("uint64_t zimm5")]==[16,5] and
                  code.count("zLowestSetBit(")==1 and parts["paths"][k][2][0][2]=="e2290","imm5")
            scalar_guards.code_guard("imm5",s,code)
        groups[k]=[b["group"],b["tag"],target]
    check(len(groups)==29 and len(selected)==36,"coverage")
    files["InnerPrimitive"] = (proof.HERE/"InnerPrimitive.lean").read_text()
    files["InnerPrimitiveRows"] = program(selected)
    info = dict(model=abi.dec.MODEL,parents=parents,dispatch=abi.dec.REPORT,decoders=len(groups),
                sites=Counter(r[-1] for r in selected),trials=ids)
    return files,dict(selected=selected,groups=groups,route=projection),info


def main():
    cli = proof.parser(__doc__)
    for key in ("operands","paths","guarded","builtin","replies"):
        cli.add_argument("--"+key,type=Path,required=True)
    a = cli.parse_args()
    files,tables,info = audit(a)
    proof.seal(a,REPORT,files,tables,info,"import InnerPrimitiveRows\nopen NiuePay.InnerPrimitive",FALSE)
    print("Verified 12 low scans and 24 IT operands under T16 fetch provenance.")


if __name__=="__main__":
    main()
