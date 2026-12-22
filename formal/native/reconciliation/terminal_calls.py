"""Specialize the joint step proof to all thirty terminal decoder bodies."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_bindings as bindings
import execution_edges as edges
import thumb_matrix as matrix
import top_lower

check,digest,read = edges.check,edges.digest,edges.read
HERE = Path(__file__).resolve().parent
PIN = "b16b488db2b1bad08ec90623bb75b08bf96113f479e096ee9111b4b911d53cf4"


def queries(source,model):
    """Read all finite predicate arguments. Keep feature access and mode as observations."""
    index=edges.census.index(model)
    def body(name):
        return model[index["z"+name]]
    for key,tag in (("HaveSBExt","SB"),("HaveSelfHostedTrace","TRF"),("HaveFeatCLRBHB","CLRBHB")):
        check(f"function {key} () = {{\n    return(IsFeatureImplemented(FEAT_{tag}))\n}}" in source,
              "different feature read")
        edges.census.correspond(f"""
            bool z{key}(unit zgsz31) {{
              __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
              bool zcbz31;
              zcbz31=zIsFeatureImplemented(zFEAT_{tag});
              goto cleanup_1; goto end_cleanup_2;
              cleanup_1: ; goto end_function_3;
              end_cleanup_2: ; end_function_3: ; return zcbz31;
              end_block_exception_4: ; return false;
            }}""".encode(),body(key))
    check("function EndOfInstruction () = {\n    throw(Error_ExceptionTaken())\n}" in source
          and top_lower.ERRORS==dict(See=0,Undefined=1,Unpredictable=2,ExceptionTaken=3,SError=4),
          "different error representation")
    edges.census.correspond(b"""
        unit zEndOfInstruction(unit zgsz31) {
          __label__ end_function_1, end_block_exception_2;
          unit zcbz31;
          struct zexception zgaz31;
          CREATE(zexception)(&zgaz31);
          zError_ExceptionTaken(&zgaz31,UNIT);
          COPY(zexception)(current_exception,zgaz31);
          have_exception=true;
          COPY(sail_string)(throw_location,"src/builtins.sail:52.4-52.33");
          KILL(zexception)(&zgaz31);
          goto end_block_exception_2;
          KILL(zexception)(&zgaz31);
          end_function_1: ; return zcbz31;
          end_block_exception_2: ; return UNIT;
        }""",body("EndOfInstruction"))

    gate=matrix.gate
    c={k:body(k).decode() for k in gate.C_NAMES}
    projected,_=matrix.read_getters(c,model,index)
    tests=gate.values(source,source,source,projected)
    it=gate.parse("InITBlock",c["InITBlock"],"bool",("unit",))
    sail,compiled=[],[]
    for mode in (0,1):
        sail.append([])
        compiled.append([])
        for flags in range(256):
            res,calls=gate.execute(it,{"zInstrSet_T32":1,"zPSTATE.zIT":flags},0,functions={
                "zCurrentInstrSet":lambda _:mode,
                "eq_zInstrSet":lambda x,y:int(x==y)})
            check(calls==[("zCurrentInstrSet",(0,)),("eq_zInstrSet",(mode,1))] and res in (0,1),
                  "wrong instruction set query")
            sail[-1].append(int(mode==1 and flags%16!=0))
            compiled[-1].append(res)
    check(sail==compiled and tests["sail"]==tests["c"],"different query outcome")
    return {"sail":[tests["sail"],sail],"c":[tests["c"],compiled]}


def lean_table(data):
    return "⟨"+",".join("["+",\n  ".join("["+",".join("true" if x else "false" for x in row)+"]"
                                           for row in t)+"]" for t in data)+"⟩"


def program(short,sigs,data):
    rows=[]
    for name,case in sorted(short.items()):
        if {"assertCond","cond"} & set(case["guards"]):
            check(sigs[name][0]==["cond","zcond",4],"wrong test argument")
        test=str(case["conditional"]).lower()
        guards="["+",".join("."+g for g in case["guards"])+"]"
        leaf=case["leaf"]
        rows.append(f'  if fn = "{name}" then some ⟨{test},{guards},.{leaf}⟩ else')
    return "\n".join(["import TerminalStep",
        "namespace NiuePay.TopControl.Terminal","open Relation",
        "set_option autoImplicit false","set_option maxRecDepth 65536","set_option maxHeartbeats 8000000",
        "def lookup (fn : String) : Option Plan :=",*rows,"  none",
        "def cm : Predicates := "+lean_table(data["c"]),
        "def sm : Predicates := "+lean_table(data["sail"]),"""
theorem predicates : cm = sm := by rfl

def dimensions (t : Predicates) :=
  t.passed.length == 16 && t.passed.all (fun r => r.length == 16) &&
    t.inside.length == 2 && t.inside.all (fun r => r.length == 256)

theorem sizes : dimensions cm = true := by decide +kernel

variable {α β γ : Type} {R : α → β → Prop} {first : Execute α} {second : Execute β}
    {externalC : Handler α} {externalS : Handler β}
    {viewC : World α → Machine} {viewS : World β → Machine}

theorem step (h : Remaining lookup R first second externalC externalS viewC viewS)
    (readC : α → γ) (readS : β → γ) (same : ∀ a b, R a b → readC a = readS b)
    (depth count : Nat) {c s} (start : State R c s) :
    (record (run patched (connected (install lookup true cm viewC first) externalC true)
      depth .step []) count c).map (observe readC) =
    (record (run sail (connected (install lookup false sm viewS second) externalS false)
      depth .step []) count s).map (observe readS) :=
  from_decoders (restrict h predicates) readC readS same depth count start

#print axioms predicates
#print axioms sizes
#print axioms step
end NiuePay.TopControl.Terminal
"""])


def inputs(packet,arm):
    c=arm/"compiler"
    file=c/"fixed/arm-v9.4-a/c/armv9.c"
    formals=c/"formals/formals.json"
    files,more,_,base=bindings.extend(packet,arm,c/"fixed/dispatch.json",formals)
    cases=json.loads(read(c/"edges/report.json",2<<20,edges.PIN))
    bound=json.loads(read(c/"bindings/report.json",1<<20,bindings.PIN))
    short=cases["erased"]
    leaves=dict(DecodeLeaves=(HERE/"DecodeLeaves.lean").read_text(),DecodeCases=edges.proof(short))
    check(cases["proof"]=={k:digest(v.encode()) for k,v in leaves.items()} and
          bound["inputs"]["modules"]=={k:digest(v.encode()) for k,v in more.items()},
          "changed proof inputs")
    model=read(file,512<<20,edges.formals.MODEL)
    tables=queries(edges.sources(packet)[0],model)
    sign=json.loads(read(formals,2<<20,bindings.FORMALS))
    step=(HERE/"TerminalStep.lean").read_text()
    gen=program(short,sign,tables)
    closure=files|more|leaves
    old=base["outputs"]|bound["outputs"]|cases["results"]
    check(len(closure)==136 and old.keys()==closure.keys(),"wrong closure")
    doc=dict(bindings=bindings.PIN,edges=edges.PIN,step=digest(step.encode()),program=digest(gen.encode()))
    return closure|dict(TerminalStep=step,TerminalProgram=gen),old,doc


def validate(extra):
    keys={"TerminalStep":["exits","body","restrict"],
          "TerminalProgram":["predicates","sizes","step"]}
    check(extra.keys()==keys.keys(),"missing step proof")
    for k,names in keys.items():
        for raw,name in zip(extra[k].strip().splitlines(),names,strict=True):
            prefix=f"'NiuePay.TopControl.Terminal.{name}' "
            check(raw.startswith(prefix) and raw[len(prefix):] in
                  ("does not depend on any axioms","depends on axioms: [propext, Classical.choice, Quot.sound]"),
                  "unexpected terminal dependencies")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    args=p.parse_args()
    files,old,doc=inputs(args.packet,args.arm)
    if args.archive:
        report=json.loads(read(args.archive/"report.json",1<<20,PIN))
        validate(report["results"])
        check(dict(**doc,results=report["results"])==report and
              read(args.archive/"TerminalProgram.lean",1<<20)==files["TerminalProgram"].encode(),
              "changed terminal program")
        print("Matched 30 terminal handlers and 768 predicate inputs. No Lean execution.")
        return
    check(args.lean_bin,"supply --lean-bin")
    with TemporaryDirectory() as tmp:
        logs=edges.audit.replay(files,Path(tmp).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
    check({k:logs[k] for k in old}==old,"different parent reports")
    extra={k:logs[k] for k in logs.keys()-old.keys()}
    validate(extra)
    args.out.mkdir()
    (args.out/"TerminalProgram.lean").write_text(files["TerminalProgram"])
    edges.gen.write(args.out/"report.json",dict(**doc,results=extra))
    print("Rebuilt 138 modules.",edges.gen.file_sha(args.out/"report.json"))


if __name__=="__main__":
    main()
