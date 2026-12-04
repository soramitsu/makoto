"""Prove termination of every cycle in the linked PMULL CRC64 helper and its public slice entry."""
import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import crc64_machine
import crc64_edges
from crc16 import inputs, zext
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.checksum_domains import lean


def rank(code):
    loops={}
    interior=set()
    for end,w in enumerate(code):
        target=crc64_machine.branch_target(end,w)
        if target is None or target>=end or w&0xff000010!=0x54000000:
            continue
        if any(crc64_machine.branch_target(i,code[i]) is not None for i in range(target,end)):
            continue
        cc=w&15
        cmp=code[end-1]
        if cc==8:
            reg=cmp>>5&31
            stride=1+(cmp>>10&4095)
            kind=f".chunk {stride}"
            update=end-2
            limit=31
        elif cc==1 and cmp&0xffc00000==0xf1000000:
            reg=cmp&31
            kind=".one"
            update=end-1
            limit=31
        else:
            require(cc==1 and cmp&0xffe0fc1f==0xeb00001f,"unrecognized counted machine loop")
            reg,limit=(cmp>>16)&31,(cmp>>5)&31
            update,= [j for j in range(target,end-1) if code[j]&0xffc00000 in (0x91000000,0xd1000000) and code[j]&31==reg]
            kind=".upThree" if code[update]>>30==2 else ".downThree"
        loops[target]=(end,update,reg,limit,kind)
        interior.update(range(target+1,end+1))
    # Any missed cycle leaves a cycle in the residual graph. Its topological
    # sort below and the kernel's per-PC decreasing-credit check both reject it.
    require(loops, "missing CRC64 loops")
    graph={}
    for i,w in enumerate(code):
        if i in interior:
            continue
        if i in loops:
            graph[i]=(loops[i][0]+1,)
        elif w==0xd65f03c0:
            graph[i]=()
        else:
            dest=crc64_machine.branch_target(i,w)
            graph[i]=(i+1,) if dest is None else ((dest,) if w>>26==5 else (i+1,dest))
    require(all(t in graph for ts in graph.values() for t in ts),"unmodeled entry into a counted loop")
    credit={}
    for pc in TopologicalSorter(graph).static_order():
        credit[pc]=1+max((credit[t] for t in graph[pc]),default=0)
    return loops,credit


def counterexample(image,address,code,loops,update=False):
    # The original edge and mutant share the complete prefix of this run. Each
    # input byte remains symbolic. The mutated branch itself changes only PC.
    # Prefer a scalar byte-loop backedge when one exists. An unrolled short
    # path supplies an equally observable Z flag at its fixed length tests.
    counters = {end for end, _, _, _, kind in loops.values() if kind == ".one"}
    table = crc64_edges.Table(image)
    for match_counter in (True, False):
        for size in (10, 8, 2, 7):
            seed=inputs(0,64) if update else zext(crc64_edges.MASK,64)
            cpu=crc64_edges.CPU(image,table,address,code,seed,inputs(64,8*size),size,False,update)
            steps=0
            while cpu.pc is not None:
                pc=cpu.pc
                conditional = code[pc] & 0xff00001e == 0x54000000
                if conditional and (not match_counter or pc in counters) and cpu.condition(1):
                    require(cpu.stack == 2, "short CRC path lost its saved frame")
                    flags = cpu.flags
                    changed=code.copy()
                    changed[pc] = 0x54000001  # B.NE to its own PC
                    cpu.words = changed
                    cpu.step()
                    require(cpu.pc == pc and cpu.flags == flags, "mutated edge failed to loop")
                    return pc,changed[pc],steps,size,flags
                require(steps<256, "unexpected short-copy trace")
                cpu.step()
                steps+=1
    raise ValueError("no reached comparison with a nonzero result in short CRC path")



def wrapper_proof(start,wrapper,addr):
    return [
        f"private def wrapper : Array Nat := #{words(wrapper)}",
        f"theorem wrapperShape : Norito.Native.ReleaseCrc.decode wrapper {start} = some {addr} := by decide +kernel",
        "theorem checksumReturns (base lo hi size : Nat) (ord : lo ≤ hi) (fits : hi ≤ size) :",
        f"    match Norito.Native.ReleaseCrc.exec wrapper {start} base lo hi size with",
        "    | some (.returned _) => True",
        f"    | some (.tail dest dst src n) => dest = {addr} ∧ dst = 0 ∧ src = base+lo ∧ n = hi-lo ∧ Returns raw rows 0",
        "    | none => False := by",
        "  rw [Norito.Native.ReleaseCrc.validSpan wrapperShape ord fits]; by_cases h : lo = hi <;> simp [h,helperReturns]",
    ]


def run(imagefile,corefile,out,previous=None):
    image=Image(imagefile)
    timed=corefile is None
    symbol="_mk_crc64_update" if timed else "_mk_crc64_xz_copy"
    machine=crc64_machine.check(imagefile,symbol,False)
    addr,raw=image.symbol(symbol)
    code=words(raw)
    loops,credit=rank(code)
    pc,changed,steps,size,(left,right)=counterexample(image,addr,code,loops,timed)
    wrapper=[]
    if timed:
        identity=dict(abi="arbitrary 64-bit incoming CRC, stable source and optional disjoint destination", helper_sha256=sha(raw))
    else:
        core=json.loads(corefile.read_bytes())
        fn,= [i for i,f in enumerate(core["fns"]) if f["name"]=={"module":"frame","name":"crc64_xz"}]
        start,caller_code=image.core_entries(core)[fn]
        wrapper=wrapper_proof(start,caller_code,addr)
        identity=dict(core_sha256=sha(corefile.read_bytes()),entry="frame::crc64_xz",entry_address=start)
    require(machine["whole_routine_words"]==len(code),"unverified CRC64 instruction effects")
    out=out.resolve()
    lean(out,"Flow",(HERE.parent/"Flow.lean").read_text())
    lean(out,"CrcSpan",(HERE/"CrcSpan.lean").read_text())
    rows=[]
    for i in range(len(code)):
        loop="none"
        if i in loops:
            end,update_pc,reg,limit,kind=loops[i]
            loop=f"some ⟨{end},{update_pc},{reg},{limit},{kind}⟩"
        rows.append(f"⟨{credit.get(i,0)},{loop}⟩")
    template = (HERE/"crc64_progress.lean.inc").read_text()
    archived = json.loads(previous.read_bytes()) if previous is not None else None
    chunk_evidence = None
    if archived is None or "rank_chunks" in archived:
        from release.crc64_rank_chunks import prove
        source, chunk_evidence = prove(out, template, code, rows, pc, changed, left, right, wrapper)
    else:
        # Historical replays regenerate their original module and obligation digest.
        source=template+"\n"+"\n".join([
            f"private def raw : Array Nat := #{code}",f"private def rows : Array Row := #[{','.join(rows)}]",
            "private theorem checked : (List.range rows.size).all (localCheck raw rows) = true := by decide +kernel",
            "theorem helperReturns : Returns raw rows 0 := by",
            "  exact checkedReturns _ _ _ (by decide +kernel) (admitted checked)",
            *wrapper,
            f"private def altered := raw.set! {pc} {changed}",
            "theorem wrongBackedgeRejected : (List.range rows.size).all (localCheck altered rows) = false := by decide +kernel",
            f"theorem selfEdge : Norito.Native.ReleaseCrc.branchTarget {4*pc} altered[{pc}]! 5 19 = some {4*pc} ∧ "
            f"altered[{pc}]! &&& 0xff00001f = 0x54000001 := by decide +kernel",
            f"theorem spins (k : Nat) : followNE altered {left} {right} {4*pc} k = some {4*pc} :=",
            f"  staysAt altered {left} {right} {4*pc} {changed} (by decide) (by decide +kernel) (by decide) selfEdge.1 k",
            "end Norito.Release.Crc64Progress\n"])
        lean(out,"Crc64Progress",source)
    result=dict(image_sha256=sha(image.data),obligation_sha256=sha(source.encode()),
                helper=symbol,address=addr,words=len(code),
                loop_sites=[dict(start=addr+4*i,backedge=addr+4*end,kind=kind) for i,(end,_,_,_,kind) in loops.items()],
                mutation=dict(pc=addr+4*pc,witness_length=size,copy=False,steps_to_self_edge=steps,new_word=changed),
                domain=machine["domain"])
    result.update(identity)
    if chunk_evidence is not None:
        result["rank_chunks"] = chunk_evidence
    if previous is not None:
        if chunk_evidence is not None:
            require(sha((previous.parent/"RankBase.lean").read_bytes()) == chunk_evidence["base_sha256"],
                    "stale CRC64 rank model")
            for block in chunk_evidence["blocks"]:
                name = f"RankBlock{block['first']}.lean"
                require(sha((previous.parent/name).read_bytes()) == block["source_sha256"], "stale CRC64 rank block")
        require(json.loads(previous.read_bytes())==result and sha((previous.parent/"Crc64Progress.lean").read_bytes())==result["obligation_sha256"],
                "stale CRC64 progress replay")
    write_json(out/"progress.json",result)
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("image","out"):
        p.add_argument("--"+arg,type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--core",type=Path,help="release Core certificate for the public CRC64 span wrapper")
    mode.add_argument("--timed",action="store_true",help="verify the seeded _mk_crc64_update in the timing executable")
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    print("Proved CRC64 loop and caller progress:",len(run(a.image,a.core,a.out,a.replay)["loop_sites"]))
