"""Prove finite release SHA-512 finalization through both output loops and both compressor calls."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release import fixed_rounds
from release.compose_sha_final_domains import source_domains
from release.control_bounds import successors
from sha_bytes import OtherLength, bits
from sha_final import Final, bytes_le, symbolic

WIDTHS = (48, 64, 28, 32)
FLAGS = {0x38:"tagHigh",0x4c:"widthEqual",0x60:"widthDiffers",0xcc:"lastByte",0xe0:"oneBlock",
         0x248:"groupsRemain",0x250:"noTail",0x284:"bytesRemain",0x2a0:"guardDiffers"}


class Trace(Final):
    def cut(self, addr, code, pc):
        self.path.append(pc)
        return super().cut(addr, code, pc)


def observed(image, imports, base, code, target, tag, residue, good):
    state = Trace(image,imports)
    state.path = []
    state.width = 128
    state.compressor = target
    width = WIDTHS[tag]
    lowbits = bits(residue,7)+tuple(("low",i) for i in range(7,64))
    ctx = (bytes_le(tag,4)+symbolic("padding",4)+symbolic("state",64)+symbolic("block",128)
           +bytes_le(lowbits,8)+symbolic("high",8))
    state.reg[0] = state.region("ctx",ctx)
    out = state.region("out",symbolic("old",width),mutable=True)
    state.reg[1] = state.region("desc",bytes_le(out,8)+bytes_le(width if good else OtherLength(width),8))
    if not good:
        state.regions["out"] = 0
    state.run(base,code)
    require(state.reg[0]==int(good),"wrong finalizer success flag")
    return state.path,len(state.compressions)


def ops_for(image, base, code, target):
    imports,probes=linkage(image)
    values=[]
    for i,w in enumerate(words(code)):
        at=base+4*i
        kind,nexts=successors(at,w,imports,probes,image.starts,None)
        if kind=="return":
            op=("ret",)
        elif kind=="stop":
            require(imports[at+4*signed(w%2**26,26)]=="___stack_chk_fail","unexpected terminated import")
            op=("failed",)
        elif kind=="call":
            require(nexts==(target,at+4),"unverified SHA finalizer call")
            op=("compress",)
        elif kind=="choose":
            require(nexts[0]==at+4,"unexpected fallthrough")
            op=("cond",FLAGS[i*4],(nexts[1]-base)//4,i+1)
        elif i*4 in (0x1bc,0x1d8,0x244,0x278):
            op={0x1bc:("align",),0x1d8:("copyLeft",),0x244:("subtract",(w>>10)%4096),
                0x278:("advanceByte",)}[i*4]
        else:
            require(len(nexts)==1 and base<=nexts[0]<base+len(code),"unexpected finalizer transfer")
            op=("go",(nexts[0]-base)//4)
        values.append(op)
    return values


def path(ops,tag,good,pad,stable,*,until=None,states=None):
    pc,aligned,left=0,0,0
    traversed=[]
    while len(traversed)<500:
        if until is not None and pc==until:
            return traversed, (pc,aligned,left)
        traversed.append(pc)
        if states is not None:
            states.append((pc,aligned,left))
        kind,*args=ops[pc]
        if kind in ("ret","failed"):
            return traversed,None
        if kind=="go":
            pc=args[0]
            continue
        if kind=="cond":
            flag,yes,no=args
            take={"tagHigh":tag>2,"widthEqual":good,"widthDiffers":not good,"lastByte":pad=="last",
                  "oneBlock":pad=="early","groupsRemain":left!=0,"noTail":WIDTHS[tag]==aligned,
                  "bytesRemain":WIDTHS[tag]!=aligned,"guardDiffers":not stable}[flag]
            pc=yes if take else no
            continue
        if kind=="align":
            aligned=WIDTHS[tag]//8*8
        elif kind=="copyLeft":
            left=aligned
        elif kind=="subtract":
            left=(left-args[0])%2**64
        elif kind=="advanceByte":
            aligned+=1
        else:
            require(kind=="compress","unknown progress operation")
        pc+=1
    raise ValueError("cyclic caller progress projection")


def literal(op):
    return "."+op[0]+"".join(" "+("."+v if isinstance(v,str) else str(v)) for v in op[1:])


def run(image,core,out,compressor_dir=None):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    source_domains(core)
    entries={"::".join(core["fns"][i]["name"][k] for k in ("module","name")):(pc,raw)
             for i,(pc,raw) in image.core_entries(core).items()}
    base,code=entries["sha512::finalize"]
    target,compressor=entries["sha512::compress"]
    require(len(code)==176*4,"changed SHA-512 finalizer extent")
    if compressor_dir is None:
        compressor_dir=out/"compressor"
        compressor_dir.mkdir(exist_ok=True,parents=True)
        cost=fixed_rounds.run(image,core,compressor_dir,modules=("sha512",))
    else:
        compressor_dir=Path(compressor_dir).resolve()
        cost=json.loads((compressor_dir/"fixed-rounds.json").read_bytes())
    c=cost["entries"]["sha512::compress"]
    raw=words(code)
    require(cost["image_sha256"]==sha(image.data) and c["pc"]==target and c["machine_sha256"]==sha(compressor)
            and c["proof_sha256"]==sha((compressor_dir/"CompressorSha512.lean").read_bytes())
            and c["instructions_including_ret"]==4801,"wrong compressor progress proof")
    # Resolve ADRP/ADD at the real cursor, then read each little-endian u64 from
    # immutable Mach-O __TEXT. The Lean module rechecks the relocation arithmetic.
    adrp=raw[0x3c//4]
    imm=((adrp>>5)&0x7ffff)*4+((adrp>>29)&3)
    table=((base+0x3c)//4096+signed(imm,21))*4096+((raw[0x40//4]>>10)&4095)
    mapbytes=image.read(table,24)
    require(tuple(int.from_bytes(mapbytes[i:i+8],"little") for i in (0,8,16))==WIDTHS[:3],"unexpected digest widths")
    ops=ops_for(image,base,code,target)
    image_hash=sha(image.data)
    imports,probes=linkage(image)
    imports_found={base+4*i:imports.get(base+4*i+4*signed(w%2**26,26)) for i,w in enumerate(raw)
                   if w>>26==37 and base+4*i+4*signed(w%2**26,26)!=target}
    require(sorted(imports_found.values())==["___stack_chk_fail","_bzero"],"unknown imports")
    calls=[base+4*i for i,op in enumerate(ops) if op==("compress",)]
    require(len(calls)==2,"missing compression")
    grouped=defaultdict(list)
    maxcost=0
    maxwords=0
    for tag in range(4):
        for good in (False,True):
            for pad in ("early","late","last"):
                for stable in (False,True):
                    pcs,_=path(ops,tag,good,pad,stable)
                    internal=pcs.count((calls[0]-base)//4)+pcs.count((calls[1]-base)//4)
                    total=len(pcs)+4801*internal
                    grouped[(tag,good)].append((pad,stable,len(pcs),internal,total))
                    maxcost=max(maxcost,total)
                    maxwords=max(maxwords,len(pcs))
    early_limit=max(row[-1] for (_,good),rows in grouped.items() if good for row in rows if row[0]=="early")
    wrong_limit=max(row[-1] for (_,good),rows in grouped.items() if not good for row in rows)
    # Cross-check normal traces against the existing full-register, full-memory
    # interpreter for every size/tag class, including all message-length residues.
    observed_classes=0
    for tag in range(4):
        for good in (False,True):
            for residue in range(128 if good else 1):
                pad="last" if residue==127 else "early" if residue<112 else "late"
                pcs,_=path(ops,tag,good,pad,True)
                seen,calls_made=observed(image,imports,base,code,target,tag,residue,good)
                require(seen==pcs and calls_made==sum(ops[i]==("compress",) for i in pcs),
                        "control trace differs from release SHA execution")
                observed_classes+=1

    bounddir=out/"control"
    bounddir.mkdir(exist_ok=True)
    module_path=[out,bounddir,compressor_dir]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,module_path)))
    def check(folder,name,src):
        module_env=dict(env,LEAN_PATH=os.pathsep.join(map(str,[folder]+[p for p in module_path if p!=folder])))
        source=folder/(name+".lean")
        source.write_text(src)
        cmd=["lean","-j4","-DElab.async=true","-DwarningAsError=true","-R",folder,"-o",source.with_suffix(".olean"),source]
        done=subprocess.run(cmd,cwd=PIN,env=module_env,text=True,capture_output=True)
        if done.returncode:
            raise ValueError(done.stdout+done.stderr)
        subprocess.run(["leanchecker",name],cwd=PIN,env=module_env,check=True)
        return done.stdout

    check(bounddir,"Flow",(HERE.parent/"Flow.lean").read_text())
    check(bounddir,"ControlBounds",(HERE/"ControlBounds.lean.inc").read_text())
    envpart=", ".join("#["+ ",".join(map(str,sorted(xs)))+"]" for xs in
                      ([target],imports,[v for v,n in imports.items() if n in ("_exit","___stack_chk_fail")],probes))
    src=["import Lean","import ControlBounds","import CompressorSha512","set_option maxRecDepth 65536","set_option maxHeartbeats 0",
         (HERE/"sha512_final_progress.lean.inc").read_text(),
         (HERE/"sha512_final_progress_cert.lean.inc").read_text(),
         f"def raw : Array Nat := #{raw}",f"def env : Env := ⟨{envpart}⟩",
         f"def program : Array Op := #[{','.join(map(literal,ops))}]",
         f"theorem decoded : (List.range raw.size).mapM (liftOne env {base} {target} raw) = some program.toList := by decide +kernel",
         f"theorem compressorIdentity : CompressorSha512.machineWords = {words(compressor)} := by decide +kernel",
         f"def machine : Array Op := (((List.range raw.size).mapM (liftOne env {base} {target} raw)).getD []).toArray",
         "theorem machineIsProgram : machine = program := by simp [machine,decoded]",
         f"def widths : List Nat := {list(mapbytes)}",
         "def le (xs : List Nat) : Nat := xs.foldr (fun b n => b+256*n) 0",
         f"theorem lookupTable : widthAddress {base+0x3c} raw[15]! raw[16]! = some {table} ∧",
         "    ([0,8,16].map (fun n => le ((widths.drop n).take 8))) = [48,64,28] := by decide +kernel",
         "theorem sourceLoads : raw[11]! = 0xf9400434 ∧ raw[12]! = 0xb9400008 ∧ raw[17]! = 0xf8687928 ∧",
         "    raw[22]! = 0x52800408 ∧ raw[43]! = 0xf9406676 ∧ raw[44]! = 0x92401ad7 := by decide +kernel",
         "theorem liveWidths : preserved raw 12 161 20 [] ∧ preserved raw 45 56 23 [] ∧",
         "    preserved raw 112 161 8 [158] ∧ preserved raw 119 146 10 [145] := by decide +kernel",
         "def initial : State := ⟨0,0,0⟩",
         "def expectedEnding (s : Bool) := if s then Exit.ret else Exit.stackFailure",
         f"def limit := {maxcost}",f"def callerFuel := {maxwords}",
         f"def caseLimit (c : Case) : Nat := if c.accepted then if c.pad == .early then {early_limit} else limit else {wrong_limit}",
         "theorem limit_bounds (c : Case) : caseLimit c ≤ limit := by",
         "  unfold caseLimit; split <;> first | decide | (split <;> decide)",
         "def Guaranteed (c : Case) : Prop := ∃ r, Runs program c initial r ∧ r.cost ≤ caseLimit c ∧",
         "  r.ending = expectedEnding c.guardSame ∧ r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0)"]
    for tag,good in grouped:
        label=f"t{tag}{int(good)}"
        yes=str(good).lower()
        branches=[]
        for pad,stable,caller_words,calls_made,total in grouped[tag,good]:
            states=[]
            path(ops,tag,good,pad,stable,states=states)
            acc,calls_left=0,0
            marks=[]
            end="ret" if stable else "stackFailure"
            for pc,group_count,left in reversed(states):
                if ops[pc]==("compress",):
                    acc+=4801
                    calls_left+=1
                acc+=1
                marks.append(f"⟨⟨{pc},{group_count},{left}⟩,⟨{acc},{calls_left},.{end}⟩⟩")
            marks.reverse()
            require(calls_left==calls_made and acc==total and len(marks)==caller_words,"trace accounting changed")
            entry=f"{label}_{pad}_{int(stable)}"
            cl=f"(⟨{tag},{yes},.{pad},{str(stable).lower()}⟩ : Case)"
            src += [f"private def trail_{entry} : List Mark := ["+",".join(marks[1:])+"]",
                    f"private theorem {entry} : Guaranteed {cl} := by",
                    f"  have steps := chainSound (show chain program {cl} {marks[0]} trail_{entry} = true by decide +kernel)",
                    f"  exact ⟨⟨{total},{calls_made},.{end}⟩,steps,by decide,by decide,by decide⟩"]
            branches.append(entry)
        src += [f"private theorem {label} (p : Padding) (s : Bool) : Guaranteed ⟨{tag},{yes},p,s⟩ := by",
                "  cases p <;> cases s"]
        src.extend(f"  · exact {branch}" for branch in branches)
    src+=["theorem allCases (c : Case) : Guaranteed c := by",
          "  obtain ⟨tag,b,pad,stable⟩ := c",
          "  have h : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide",
          "  rcases h tag with h|h|h|h <;> subst tag <;> cases b"]
    src.extend(f"  · exact t{tag}{flag} pad stable" for tag in range(4) for flag in range(2))
    src += ["theorem caseFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :",
            "    let c := classify tag capacity consumed guardSame",
            "    ∃ r, Runs program c initial r ∧ r.cost ≤ caseLimit c ∧ r.ending = expectedEnding guardSame ∧",
            "      r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) :=",
            "  allCases _"]
    src += ["theorem finalizeFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :",
            "    let c := classify tag capacity consumed guardSame",
            "    ∃ r, Runs program c initial r ∧ r.cost ≤ limit ∧ r.ending = expectedEnding guardSame ∧",
            "      r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) := by",
            "  obtain ⟨r,run,bnd,ex,calls⟩ := caseFinishes tag capacity consumed guardSame",
            "  exact ⟨r,run,Nat.le_trans bnd (limit_bounds _),ex,calls⟩",
            "theorem nativeFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :",
            "    let c := classify tag capacity consumed guardSame",
            "    ∃ r, Runs machine c initial r ∧ r.cost ≤ limit ∧ r.ending = expectedEnding guardSame ∧",
            "      r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) := by",
            "  rw [machineIsProgram]",
            "  exact finalizeFinishes tag capacity consumed guardSame"]
    # A B.NE targeting itself needs neither further data accesses nor counter updates.
    idx=0x248//4
    bad=0x54000001
    prep,at=path(ops,1,True,"early",True,until=idx)
    src += [f"def mutantWords := raw.set! {idx} {bad}",
            f"def mutant := program.set! {idx} (.cond .groupsRemain {idx} {idx+1})",
            f"theorem decodedMutation : (List.range mutantWords.size).mapM (liftOne env {base} {target} mutantWords) = some mutant.toList := by decide +kernel",
            "def before (p : Array Op) (c : Case) : Nat → State → Option State",
            "  | 0,s => some s | n+1,s => do",
            "    let o ← p[s.pc]?; match step o c s with",
            "    | .next t | .compressor t => before p c n t | .done _ => none",
            "def outputStart (tag : Fin 4) : State :=",
            "  let aligned := BitVec.ofNat 64 (digestWidth tag) &&& 0xfffffffffffffff8",
            "  ⟨119,aligned,aligned⟩",
            "def outputCount (c : Case) : Nat → State → Option (Nat × Nat × Nat)",
            "  | 0,_ => none | n+1,s => do",
            "    if s.pc = 162 then return (0,0,0)",
            "    let o ← program[s.pc]?",
            "    match step o c s with",
            "    | .next t =>",
            "      let (dt,groups,tail) ← outputCount c n t",
            "      return (dt+1,groups+(if s.pc=119 then 1 else 0),tail+(if s.pc=152 then 1 else 0))",
            "    | _ => none",
            "theorem outputLoops (tag : Fin 4) (old8 old10 : BitVec 64) :",
            "    let c : Case := ⟨tag,true,.early,true⟩",
            "    let n := digestWidth tag",
            "    before program c 17 ⟨102,old8,old10⟩ = some (outputStart tag) ∧",
            "    outputCount c 256 (outputStart tag) = some (28*(n/8)+2+(if n%8=0 then 0 else 3+10*(n%8)),n/8,n%8) := by",
            "  constructor",
            "  · rfl",
            "  · have h : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide",
            "    rcases h tag with h|h|h|h <;> subst tag <;> decide +kernel",
            "def witness : Case := ⟨1,true,.early,true⟩",
            f"def stuckState : State := ⟨{at[0]},{at[1]},{at[2]}⟩",
            f"theorem mutationReached : before mutant witness {len(prep)} initial = some stuckState := by decide +kernel",
            f"theorem stuckWord : mutant[stuckState.pc]? = some (.cond .groupsRemain {idx} {idx+1}) := by decide +kernel",
            f"theorem stuckStep : step (.cond .groupsRemain {idx} {idx+1}) witness stuckState = .next stuckState := by decide +kernel",
            "theorem mutationNeverReturns (gas : Nat) : walk mutant witness gas stuckState = none := by",
            "  induction gas with | zero => rfl | succ n ih => simp [walk,stuckWord,stuckStep,ih]",
            "open Lean in", "run_cmd do",
            "  for n in #[``nativeFinishes, ``finalizeFinishes, ``outputLoops, ``decoded, ``liveWidths, ``mutationNeverReturns] do",
            "    for a in ← collectAxioms n do",
            "      unless #[`propext, `Classical.choice, `Quot.sound].contains a do",
            '        throwError "unexpected proof dependency {a} for {n}"',
            "#print axioms nativeFinishes","#print axioms outputLoops","end Sha512FinalProgress"]
    module="Sha512FinalProgress"
    src="\n".join(src)+"\n"
    audit=check(out,module,src)
    (out/"axiom-audit.log").write_text(audit)
    result=dict(image_sha256=image_hash,entry="sha512::finalize",pc=base,complete_instruction_bound=maxcost,
                maximum_caller_words=maxwords,compressor_calls=calls,callee=target,callee_instructions=4801,
                proof_sha256=sha(src.encode()),one_block_maximum=early_limit,
                bad_capacity_maximum=wrong_limit,
                full_sha_interpreter_cases=observed_classes,concrete_control_classes=48,widths=list(WIDTHS),
                width_table=table,output_loops=[base+0x248,base+0x284],darwin_imports=imports_found,
                domain="all four valid SHA algorithm tags, arbitrary u64 output capacity and consumed counter, valid disjoint context/output/private stack, returning Darwin bzero; includes guard failure terminal",
                mutation=dict(pc=base+0x248,original=raw[idx],replacement=bad,callee_returning=True,
                              trace_to_mutated_branch=len(prep),vector_counter=at[2]),
                theorem="Sha512FinalProgress.nativeFinishes",width_table_bytes=list(mapbytes))
    write_json(out/"sha512-final-progress.json",result)
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    parser.add_argument("--compressor-dir",type=Path)
    a=parser.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.compressor_dir))
