"""Prove a bounded instruction count for every short tail of the linked Norito UTF-8 validator."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from crc16 import Offset
from flow import literal, signed, words
from macho import Image, require
from norito import sha, write_json
from release.guards import compile_module
from utf8 import Routine, Scalar, ShiftedRoutine, check_scalar

FIRST, LIMIT, HEAD = 0x220,0x430,0x370
LEAD=(HEAD-FIRST)//4
RETURNS={7:"empty",127:"success",131:"reject"}


def pack(pc,n,want,left):
    require(0<=n<16 and 0<=want<4 and 0<=left<4,"unencodable progress state")
    return ((pc*16+n)*4+want)*4+left


def proposals(ws, *, head=LEAD, returns=RETURNS, dispatch=0):
    ranks={}
    active=set()
    def height(pc,n,want,left):
        state=pack(pc,n,want,left)
        if state in ranks: return ranks[state]
        require(state not in active and 0<=pc<len(ws),"cycle or escape from tail")
        active.add(state)
        w=ws[pc]
        def next_at(q,rem=n,k=want,c=left): return height(q,rem,k,c)
        def branch(p,word,shift,width): return p+signed(word>>shift & ((1<<width)-1),width)
        if w==0xd65f03c0:
            require(pc in returns,"unexpected scalar RET")
            score=1
        elif w==0xeb090042:
            b=ws[pc+1]
            score=2+(next_at(pc+2,n-want) if want<=n else next_at(branch(pc+1,b,5,19),0))
        elif w==0xf100058c:
            require(left>0,"continuation counter underflow")
            score=2+next_at(pc+2 if left==1 else branch(pc+1,ws[pc+1],5,19),c=left-1)
        elif w==0xd1000442:
            require(n>0,"lead count underflow")
            score=1+next_at(pc+1,n-1)
        elif w in (0x9a889509,0x9a899529):
            k=1 if w==0x9a889509 else want
            score=1+max(next_at(pc+1,k=k),next_at(pc+1,k=k+1))
        elif w==0xaa0903ec:
            score=1+next_at(pc+1,c=want)
        elif w & 0xff00001f == 0xb4000002:
            score=1+next_at(branch(pc,w,5,19) if n==0 else pc+1)
        elif w>>26==5:
            score=1+next_at(branch(pc,w,0,26))
        elif w & 0xff000010==0x54000000 or w & 0xfff8001f==0x36f80009:
            width=14 if w & 0xfff8001f==0x36f80009 else 19
            score=1+max(next_at(pc+1),next_at(branch(pc,w,5,width)))
        else:
            score=1+next_at(pc+1)
        active.remove(state)
        require(score<1024,"certificate field too small")
        ranks[state]=score
        return score
    start=[] if dispatch is None else [height(dispatch,n,0,0) for n in range(16)]
    leads=[0]+[height(head,n,0,0) for n in range(1,16)]
    rows=[0]*len(ws)
    for s,k in ranks.items():rows[s//256] |= k << (10*(s%256))
    return rows,start,leads,len(ranks)


def counterexample(base,raw):
    # One instruction mutation to B.NE . in the inner continuation loop. A
    # valid three-byte sequence leaves X12=1 and Z clear at the first backedge.
    relative=0x40c
    raw=bytearray(raw)
    original=struct.unpack_from("<I",raw,relative)[0]
    require(original==0x54ffff81,"unexpected continuation branch")
    replacement=original & ~(0x7ffff<<5)
    struct.pack_into("<I",raw,relative,replacement)
    routine=ShiftedRoutine(Routine(base,bytes(raw)),8)
    data=bytes([0xe1,0x80,0x80])
    state=Scalar(routine,{1:Offset("input"),2:len(data)},data)
    pc=HEAD-8
    for cost in range(60):
        if pc+8==relative:break
        pc=state.step(pc)
    require(pc+8==relative and state.x[12]==1 and state.flags[1] is False,"missing concrete loop witness")
    before=state.x.copy(),state.flags
    require(state.step(pc)==pc and (state.x,state.flags)==before,"mutant can escape")
    return dict(pc=base+relative,original=original,replacement=replacement,bytes=data.hex(),
                prefix_instructions=cost,remaining=state.x[2],need=state.x[9],left=state.x[12])


def run(image,core,out,*,checked_inputs=False):
    """When assembling separately replayed modules, verify their generated sources against the image."""

    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    fid,=[i for i,f in enumerate(core["fns"]) if f["name"]=={"module":"simdutf8","name":"valid_utf8"}]
    base,data=image.core_entries(core)[fid]
    r=Routine(base,data)
    scalar=ShiftedRoutine(r,8)
    check_scalar(scalar)
    scalar.fixed(0x40c,[0xa9477bfd,0x910203ff,0xd65f03c0,0x52800000,0xa9477bfd,0x910203ff,0xd65f03c0])
    r.fixed(FIRST,[0xb4000082,0x52800028,0x52800020,0x14000051,0x52800020,0xa9477bfd,0x910203ff,0xd65f03c0])
    ws=words(data[FIRST:LIMIT])
    rows,dispatch,leads,count=proposals(ws)
    mut=counterexample(base,data)
    def input_module(path,data):
        if checked_inputs:
            require(path.read_bytes()==data and path.with_suffix(".olean").is_file(),
                    f"missing or stale checked scalar input: {path.name}")
        else:
            path.write_bytes(data)

    model=out/"Utf8ScalarModel.lean"
    input_module(model,(HERE/"utf8_progress_scalar.lean.inc").read_bytes())
    if not checked_inputs:
        compile_module(model,out)
    src=["import Utf8ScalarModel","namespace Norito.Release.Utf8Scalar","set_option maxHeartbeats 0",
         "set_option maxRecDepth 32768",f"def code : Array Nat := {literal(ws)}",
         "def ranks : Array Nat := "+literal(rows,hex)]
    data_module=out/"Utf8ScalarCode.lean"
    input_module(data_module,("\n".join([*src,"end Norito.Release.Utf8Scalar"])+"\n").encode())
    if not checked_inputs:
        compile_module(data_module,out)
    # Reuse the constants and split kernel reductions to bound peak elaborator memory.
    partitions=8
    chunks=[]
    for part in range(partitions):
        decls=["import Utf8ScalarCode","namespace Norito.Release.Utf8Scalar",
               "set_option maxHeartbeats 0","set_option maxRecDepth 32768"]
        for pc in range(part,len(ws),partitions):
            decls.append(f"theorem checked{pc} : checkRow code ranks {pc} = true := by decide +kernel")
        path=out/f"Utf8ScalarRows{part}.lean"
        input_module(path,("\n".join([*decls,"end Norito.Release.Utf8Scalar"])+"\n").encode())
        chunks.append(path)
    if not checked_inputs:
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(lambda path: compile_module(path,out),chunks))
    src=["import Lean",*(f"import {p.stem}" for p in chunks),"namespace Norito.Release.Utf8Scalar",
         "set_option maxHeartbeats 0","set_option maxRecDepth 32768"]
    # Definitional reduction splits the finite range into concrete row lemmas.
    checks=", ".join(f"checked{i}" for i in range(len(ws)))
    src += ["theorem allChecked : (List.range ranks.size).all (checkRow code ranks) = true := by",
            f"  have represented : List.range ranks.size = {list(range(len(ws)))} := by decide +kernel",
            "  rw [represented]",f"  simp only [List.all_cons, List.all_nil, {checks}, Bool.and_self]",
            "theorem admitted : ∀ s, 0 < height ranks s → checkOne code ranks s = true := all_rows allChecked"]
    for name,index,values,minimum in (("scalar",LEAD,leads,1),("dispatch",0,dispatch,0)):
        maximum=max(values)
        # Keep the public budget linear. Publish the exact maximum of the
        # byte-independent control overapproximation for each input size as well.
        slope=(values[-1]-values[minimum]+14-minimum)//(15-minimum)
        overhead=max(0,max(values[n]-slope*n for n in range(minimum,16)))
        ending_clause = " ∧ ending ≠ .empty" if name=="scalar" else ""
        src.extend([f"def {name}Costs : List Nat := {values}",
                    f"theorem {name}Roots : (List.range 16).all (fun n => decide (n < {minimum}) ||",
                    f"    (0 < height ranks (pack {index} n 0 0) && height ranks (pack {index} n 0 0) == ({name}Costs[n]?.getD 0) &&",
                    f"      height ranks (pack {index} n 0 0) ≤ {slope}*n+{overhead} && height ranks (pack {index} n 0 0) ≤ {maximum})) = true := by decide +kernel",
                    f"theorem {name}Terminates (remaining : Nat) (nlo : {minimum} ≤ remaining) (nhi : remaining ≤ 15)",
                    "    (select : Nat → Bool) :",
                    f"    ∃ steps ending, Runs code select (pack {index} remaining 0 0) steps ending ∧",
                    f"      steps ≤ {name}Costs[remaining]?.getD 0 ∧ steps ≤ {slope}*remaining+{overhead} ∧ steps ≤ {maximum}{ending_clause} := by",
                    f"  have root := List.all_eq_true.mp {name}Roots remaining (List.mem_range.mpr (by omega))",
                    "  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at root",
                    "  rcases root with h | h",
                    "  · omega",
                    f"  · obtain ⟨steps,ending,run,lim,location⟩ := certificate_sound admitted h.1.1.1 select",
                    ("    exact ⟨steps,ending,run,by omega,by omega,by omega,location (by unfold pack; omega)⟩" if
                     name=="scalar" else "    exact ⟨steps,ending,run,by omega,by omega,by omega⟩")])
        if name=="scalar": scalar_cost=(slope,overhead,maximum)
        else: dispatch_cost=(slope,overhead,maximum)
    mi=(mut["pc"]-base-FIRST)//4
    state=pack(mi,mut["remaining"],mut["need"],mut["left"])
    alternate=pack(mi+1,mut["remaining"],mut["need"],mut["left"])
    src.extend([f"def returnPC : End → Nat | .empty => {base+FIRST+4*7} | .success => {base+FIRST+4*127} | .reject => {base+FIRST+4*131}",
                f"theorem returnedInstruction (ending : End) : code[(returnPC ending-{base+FIRST})/4]?.getD 0 = 0xd65f03c0 := by",
                "  cases ending <;> decide +kernel",
                "theorem emptyDispatch (select : Nat → Bool) : Runs code select (pack 0 0 0 0) 5 .empty := by",
                "  apply Runs.move (c:=1) (a:=pack 4 0 0 0) (b:=pack 4 0 0 0) (dt:=4) (by decide +kernel)",
                "  simp only [ite_self]",
                "  apply Runs.move (c:=1) (a:=pack 5 0 0 0) (b:=pack 5 0 0 0) (dt:=3) (by decide +kernel)",
                "  simp only [ite_self]",
                "  apply Runs.move (c:=1) (a:=pack 6 0 0 0) (b:=pack 6 0 0 0) (dt:=2) (by decide +kernel)",
                "  simp only [ite_self]",
                "  apply Runs.move (c:=1) (a:=pack 7 0 0 0) (b:=pack 7 0 0 0) (dt:=1) (by decide +kernel)",
                "  simp only [ite_self]",
                "  exact Runs.stop (by decide +kernel)",
                f"def mutant := code.set! {mi} {mut['replacement']}",
                f"theorem mutantSelf : project mutant {state} = .go 1 {alternate} {state} := by decide +kernel",
                "def followFalse (raw : Array Nat) (s : Nat) : Nat → Nat",
                "  | 0 => s",
                "  | n+1 => match project raw s with | .go _ _ b => followFalse raw b n | _ => s",
                f"theorem mutantLoops (n : Nat) : followFalse mutant {state} n = {state} := by",
                "  induction n with | zero => rfl | succ n ih => simpa only [followFalse,mutantSelf] using ih",
                "end Norito.Release.Utf8Scalar",
                "run_cmd do",
                "  for entry in [`Norito.Release.Utf8Scalar.scalarTerminates, `Norito.Release.Utf8Scalar.dispatchTerminates,",
                "      `Norito.Release.Utf8Scalar.emptyDispatch, `Norito.Release.Utf8Scalar.mutantLoops] do",
                "    for ax in ← Lean.collectAxioms entry do",
                '      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax} in {entry}"'])
    path=out/"Utf8ScalarProgress.lean"
    path.write_text("\n".join(src)+"\n")
    compile_module(path,out)
    result=dict(image_sha256=sha(image.data),routine="simdutf8::valid_utf8",start=base,entry=base+HEAD,
                dispatch_entry=base+FIRST,returns={k:base+FIRST+4*i for i,k in RETURNS.items()},
                max_steps_by_nonempty_tail=leads[1:],max_steps_by_dispatch_length=dispatch,
                scalar_linear=dict(slope=scalar_cost[0],constant=scalar_cost[1],maximum=scalar_cost[2]),
                dispatch_linear=dict(slope=dispatch_cost[0],constant=dispatch_cost[1],maximum=dispatch_cost[2]),
                checked_states=count,mutation=mut,proof_sha256=sha(path.read_bytes()),
                model_sha256=sha(model.read_bytes()),certificate_modules_sha256={p.name:sha(p.read_bytes()) for p in [data_module,*chunks]},initial="nonempty scalar entry: valid X1 cursor, 1≤X2≤15, W8=W0=1, live Darwin frame",
                theorem="Norito.Release.Utf8Scalar.scalarTerminates",dispatch_theorem="Norito.Release.Utf8Scalar.dispatchTerminates",
                semantics="progress overapproximates all byte-dependent branches; exhaustive check_scalar reruns UTF-8 classification, cursor updates and load bounds")
    write_json(out/"utf8-scalar-progress.json",result)
    return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out"):cli.add_argument(k,type=Path)
    a=cli.parse_args()
    r=run(Image(a.image),json.loads(a.core.read_bytes()),a.out)
    print(f"Checked {r['checked_states']} states with at most {r['scalar_linear']['maximum']} nonempty-tail instructions")
