#!/usr/bin/env python3
"""Check three reset observation sets against extracted instruction-width uses."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from decode_syntax import require
from top_control import MODEL, checked, source, write_json
from top_native import NEW_RUNTIME
from thumb_patch import A32, A64, PC, body, digest
from thumb_reset import ARM_INPUTS, CASES, FIELDS, MODELS, TRACE_PINS, abi, versions


HERE = Path(__file__).resolve().parent
BASIC = ["dynamic_width","through_other","mov_next","return_target"]
EXPECT = {
    "original":((4,4),(4,4),(1,1),(1,1)),
    "wrapper":((2,4),(4,4),(1,1),(1,1)),
    "extended":((2,4),(2,4),(0,1),(0,1)),
}


def increment(txt, x, n, y):
    """Bind the current PC, regenerated offset, output and add operands."""
    tight = re.sub(r"\s+","",txt)
    before = f"CONVERT_OF(lbits,fbits)(&{x},z_PC,UINT64_C(64),true);RECREATE(sail_int)(&{n});"
    after = f"RECREATE(lbits)(&{y});add_bits_int(&{y},{x},{n});"
    require(tight.count(before)==tight.count(after)==1,"PC arithmetic bindings")
    core=tight.split(before)[1].split(after)[0]
    literal = re.escape(f"CONVERT_OF(sail_int,mach_int)(&{n},INT64_C(")+r"([0-9]+)\)\);"
    simple=re.fullmatch(literal,core)
    if simple:
        return (int(simple[1]),)*2
    choice=re.fullmatch(r"if\(z__ThisInstrEnc==z__T16\)\{"+literal+r"\}else\{"+literal+r"\}",core)
    require(choice,"encoding-dependent PC arithmetic")
    return int(choice[1]),int(choice[2])


def valid_il(txt):
    """Read the valid and invalid IL arms and the assignment to the result."""
    tight = re.sub(r"\s+","",txt)
    match = re.search(
        r"if\(zil_is_valid\)\{bool(\w+);\1=\(([^;]+)\);"
        r"if\(\1\)\{zil=UINT64_C\(0b1\);\}else\{zil=UINT64_C\(0b0\);\}"
        r"(\w+)=UNIT;\}else\{zil=UINT64_C\(0b1\);\3=UNIT;\}", tight)
    require(match and tight.count("if(zil_is_valid)")==1,"syndrome assignment")
    tail=tight[match.end():]
    require(tail.count(".ztup1=zil;")==1 and re.search(r"\bzil=(?!=)",tail) is None,"IL result")
    expression=match[2]
    if expression=="INT64_C(32)==INT64_C(32)":
        return 1,1
    require(expression=="z__ThisInstrEnc!=z__T16","IL predicate")
    return 0,1


def read_plan(code):
    require(b"enum z__InstrEnc { z__A64, z__A32, z__T16, z__T32 };" in code, "encoding order")
    start = code.index(b"\nunit z__InstructionExecute(unit ")+1
    instruction=code[start:code.index(b"\n}\n",start)+2].decode()
    return (increment(instruction,"zghz3262546","zghz3262547","zghz3262548"),
            increment(body(code,PC)[1],"zghz3262524","zghz3262525","zghz3262526"),
            valid_il(body(code,A64)[1]),valid_il(body(code,A32)[1]))


def read_source(src):
    fetch=src["fetch.sail"]
    base=src["v8_base.sail"]
    require("return(if __ThisInstrEnc == __T16 then 16 else 32)" in source(fetch,"ThisInstrLength"),
            "Sail width selector")
    require("_PC = (_PC + DIV(ThisInstrLength(), 8))[63 .. 0]" in source(fetch,"__InstructionExecute"),
            "Sail sequential PC")
    require("return((_PC + DIV(ThisInstrLength(), 8))[N - 1 .. 0])" in source(fetch,"NextInstrAddr"),
            "Sail return PC")
    for name in ("AArch64_ExceptionClass","AArch32_ExceptionClass"):
        require("if il_is_valid then { il = if ThisInstrLength() == 32 then 0b1 else 0b0 } "
                "else { il = 0b1 }" in " ".join(source(base,name).split()),"Sail IL "+name)
    require("preferred_exception_return : bits(64) = NextInstrAddr(64)" in
            source(base,"AArch64_CallSupervisor"),"SVC return address")
    require("if ConditionPassed() then {" in
            source(src["instrs32.sail"],"decode_aarch32_instrs_B_T1enc_A_txt")
            and "return(ConditionHolds(AArch32_CurrentCond()))" in source(base,"ConditionPassed")
            and "return(__currentCond)" in source(fetch,"AArch32_CurrentCond")
            and "PSTATE.IT[3 .. 0] == Zeros(4) then" in source(fetch,"__DefaultCond"),
            "pinned Thumb conditional branch")
    return sum(text.count("ThisInstrLength()") for text in src.values())


def proof(data, plans):
    lines = ["import ThumbWidth","namespace NiuePay.Thumb","set_option autoImplicit false",
             "set_option maxHeartbeats 2000000","set_option maxRecDepth 8192",""]
    names = list(BASIC)
    for model,parts in plans.items():
        choices = ",".join(f"({a},{b})" for a,b in parts)
        lines.append(f"def {model} : Widths := ⟨{choices}⟩")
    lines += [
        "theorem extended_matches : Matches extended := dynamic_width",
        "theorem original_differs : ¬ Matches original := by",
        "  intro h",
        "  have e := (h 2 4096 64 true).1",
        "  exact (by decide : (4100 : Nat) ≠ 4098) e",
        "theorem wrapper_differs : ¬ Matches wrapper := by",
        "  intro h",
        "  have e := (h 2 4096 64 true).2.1",
        "  exact (by decide : (4100 : Nat) ≠ 4098) e",
    ]
    names.extend(["extended_matches","original_differs","wrapper_differs"])
    rows={}
    goals=[]
    for model,sets in data.items():
        for case,(count,t,a,b) in CASES.items():
            states=sets[case]
            require(len(states)==12+count,"trace length")
            ids=[]
            for state in states:
                require(set(state)==set(FIELDS),"field closure")
                values=tuple(state[k] for k in FIELDS)
                require(all(type(x)==int and 0<=x<2**64 for x in values),"field range")
                uid=rows.setdefault(values,len(rows))
                ids.append(f"r{uid}")
            name=model+"_"+case
            names.append(name)
            goals.append(f"theorem {name} : run {model} {str(bool(t)).lower()} {a} {b} {count} = "
                         f"[{','.join(ids)}] := by decide +kernel")
    for row,uid in rows.items():
        lines.append(f"def r{uid} : List Nat := [{','.join(map(str,row))}]")
    lines += goals+["end NiuePay.Thumb",""]
    return "\n".join(lines),names,len(rows)


def altered_rows(traces,plans):
    changed=deepcopy(traces)
    edits=[
        ("original","mov",12,"pc",4098),
        ("wrapper","svc",12,"elr1",4098),
        ("extended","svc",12,"esr1",0x46000001),
        ("extended","bkpt",12,"esr1",0xe2000001),
        ("extended","cbnz",12,"taken",1),
        ("extended","beq",12,"pc",4098),
        ("extended","arm_svc",12,"elr1",4098),
        ("original","nop_w",12,"enc",2),
        ("wrapper","mov",11,"nRW",0),
    ]
    wanted={}
    for profile,label,index,field,value in edits:
        require(changed[profile][label][index][field]!=value, "inactive row mutation")
        changed[profile][label][index][field]=value
        wanted[profile+"_"+label]=[index,field,value]
    lines=[]
    targets={}
    for line in proof(changed,plans)[0].splitlines():
        if line.startswith("theorem ") and " : run " in line:
            key=line.split()[1]
            if key not in wanted:
                continue
            targets[len(lines)+1]=key
        lines.append(line)
    require(len(targets)==len(edits),"wrong mutation count")
    return "\n".join(lines)+"\n",targets,wanted


def kernel(lean_bin,folder,text,names,bad):
    (folder/"ThumbCases.lean").write_text(text)
    (folder/"ThumbWidth.lean").write_bytes((HERE/"ThumbWidth.lean").read_bytes())
    checks=[]
    flags=["lean","-j1","-s262144","-M3000","-DwarningAsError=true"]
    env=dict(os.environ,LEAN_PATH=str(folder),LEAN_NUM_THREADS="1")

    def execute(cmd,negative=False):
        task=subprocess.run([str(lean_bin/cmd[0]),*cmd[1:]],cwd=folder,env=env,text=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        checks.append({"command":cmd,"status":task.returncode,"output":task.stdout})
        write_json(folder/"lean.json",checks)
        require(task.returncode>0 if negative else task.returncode==0,
                "unexpected prover status "+str(cmd)+" "+task.stdout[:500])
        return task.stdout

    version=execute(["lean","--version"]).strip()
    for name in ("ThumbWidth","ThumbCases"):
        execute([*flags,"-o",name+".olean",name+".lean"])
        execute(["leanchecker",name])
    labels=["NiuePay.Thumb."+name for name in names]
    (folder/"ThumbAxioms.lean").write_text(
        "import ThumbCases\n"+"".join("#print axioms "+name+"\n" for name in labels))
    ledger={}
    for line in execute([*flags,"ThumbAxioms.lean"]).splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        require(m and m[1] not in ledger,"unexpected proof ledger "+line)
        ledger[m[1]]=m[2].split(", ") if m[2] else []
        require(set(ledger[m[1]])<={"propext","Quot.sound","Classical.choice"},"extra axiom")
    require(list(ledger)==labels,"missing proof")
    source_text,targets,edits=bad
    negative=folder/"ThumbWrong.lean"
    negative.write_text(source_text)
    log=execute([*flags,negative.name],True)
    errors=re.findall(r"^ThumbWrong.lean:(\d+):\d+: error: Tactic \x60decide\x60 proved that the proposition",
                      log,re.M)
    require(list(map(int,errors))==list(targets) and log.count("error:")==len(targets)
            and log.count("is false")==len(targets),"wrong negative failure "+log[:500])
    negative.unlink()
    for name in ("ThumbWidth","ThumbCases"):
        (folder/(name+".olean")).unlink()
    return {"lean":version,"axioms":ledger,"false_observations":edits}


def comparison(data):
    pairs={}
    for left,right in (("original","wrapper"),("wrapper","extended")):
        changes={}
        for scenario in CASES:
            rows=data[left][scenario]
            diffs={}
            for i,(before,after) in enumerate(zip(rows,data[right][scenario])):
                if before!=after:
                    require(i>=12, "changed boot "+scenario)
                    diffs[i]={key:[before[key],after[key]] for key in FIELDS if before[key]!=after[key]}
            if diffs:
                changes[scenario]=diffs
        expected={"mov","nop","branch","cbz","cbnz","svc"} if left=="original" else {"svc","bkpt"}
        require(set(changes)==expected,"unexpected profile differences")
        pairs[left+"-to-"+right]=changes
    return pairs


def check_all(arm,model,collection,lean_bin,out):
    out.mkdir(parents=True,exist_ok=False)
    manifest=json.loads((collection/"collection.json").read_bytes())
    require(manifest["model"]==MODELS and manifest["runtime"]==NEW_RUNTIME and
            manifest["observations"]==TRACE_PINS and manifest["fields"]==FIELDS and
            manifest["cases"]=={key:list(value) for key,value in CASES.items()},
            "wrong model or dataset")
    for name,pin in manifest["files"].items():
        require(Path(name).name==name,"unexpected member")
        checked(collection/name,pin)
    sources={k:checked(arm/"src"/k,p).decode() for k,p in ARM_INPUTS.items()}
    width_uses=read_source(sources)
    require(width_uses==4,"unexpected width uses")
    models,first,second,sites=versions(checked(model,MODEL))
    require((collection/"wrapper.patch").read_text()==first and
            (collection/"width.patch").read_text()==second,"wrong patch")
    require(json.loads((collection/"sites.json").read_bytes())==sites,"width span identity")
    require((collection/"thumb_abi.h").read_text()==abi(models["original"]),"changed ABI")
    require((collection/"thumb_machine.c").read_bytes()==(HERE/"thumb_machine.c").read_bytes(),
            "changed controller")
    plans={name:read_plan(code) for name,code in models.items()}
    require(plans==EXPECT,"unexpected width choices")
    del models
    traces={name:json.loads(checked(collection/(name+".json"),pin)) for name,pin in TRACE_PINS.items()}
    write_json(out/"differences.json",comparison(traces))
    text,names,unique=proof(traces,plans)
    proof_log=kernel(lean_bin,out,text,names,altered_rows(traces,plans))
    for file in ("thumb_reset.py","thumb_patch.py","thumb_machine.c","thumb_audit.py",
                 "thumb_variant.py","top_control.py","top_lower.py","top_reader.py","top_correction.py",
                 "top_native.py","decode_syntax.py"):
        shutil.copyfile(HERE/file,out/file)
    report={"collection":digest((collection/"collection.json").read_bytes()),
            "model":MODELS,"sources":ARM_INPUTS,"choices":plans,"source_width_uses":width_uses,
            "trace":TRACE_PINS,"trials":len(CASES)*len(MODELS),
            "steps":sum(case[0]+11 for case in CASES.values())*len(MODELS),
            "states":sum(case[0]+12 for case in CASES.values())*len(MODELS),
            "fields":len(FIELDS),"distinct_rows":unique,"proof":proof_log,
            "shared_conditional_branch_result":{
                profile:{key:{field:rows[key][12][field] for field in ("Z","IT","cond","opcode","taken","pc")}
                         for key in ("beq","bne")} for profile,rows in traces.items()}}
    report["files"]={p.name:digest(p.read_bytes()) for p in sorted(out.iterdir()) if p.is_file()}
    write_json(out/"report.json",report)
    print(f"{len(names)} proof checks, {report['trials']} complete reset trials, "
          f"{report['states']} rows, {len(proof_log['false_observations'])} false observations rejected")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("arm","model","collection","lean-bin","output"):
        parser.add_argument("--"+key,required=True,type=Path)
    args=parser.parse_args()
    check_all(args.arm,args.model,args.collection,args.lean_bin.resolve(),args.output.resolve())


if __name__=="__main__":
    main()

