"""Check instruction-level progress of the linked PMULL CRC16 and its tail wrapper."""
import argparse
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import crc16
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from release.checksum_domains import lean


def ops(code):
    """Suggest a projection. Lean decodes each admitted raw instruction independently."""
    rows={}
    for pc,w in enumerate(code):
        if 3 <= pc < 0xdc//4:
            continue
        rd,rn,imm = w&31,(w>>5)&31,(w>>10)&4095
        reg=9 if 0xe8//4 < pc < 0x2bc//4 else 1
        high=w&0xffc00000
        op=".next"
        if w==0xd65f03c0:
            op=".ret"
        elif pc==0:
            op=".desc"
        elif pc==1:
            op=".bounds"
        elif w&0xff000010==0x54000000:
            op=f".branch {w&15} {pc+signed((w>>5)%2**19,19)}"
        elif w&0xff000000==0xb4000000:
            op=f".cbz {pc+signed((w>>5)%2**19,19)}"
        elif w>>26==5:
            op=f".jump {pc+signed(w%2**26,26)}"
        elif high==0xf1000000 and rd==31 and rn==reg:
            op=f".cmp {imm}"
        elif high in {0xd1000000,0xf1000000} and rn==reg and (rd==reg or pc==0xe8//4 and rd==9):
            op=f".sub {imm} {str(high==0xf1000000).lower()}"
        rows[pc]=op
    return rows


def model(code):
    rows=ops(code)
    out=["private def body : Program",*(f"  | {pc} => {op}" for pc,op in rows.items() if op != ".next"),"  | _ => .next",
         "private def candidate (pc : Nat) : Op := if pc < 3 ∨ (0xdc/4 ≤ pc ∧ pc < "+str(len(code))+") then body pc else .bad",
         f"private def raw : Array Nat := #{code}",
         "private def imageCode (pc : Nat) : Op := if pc < 3 ∨ (0xdc/4 ≤ pc ∧ pc < raw.size) then decode pc raw[pc]! else .bad",
         "private theorem lifted : imageCode = candidate := by",
         f"  have inside : ∀ i : Fin {len(code)}, imageCode i = candidate i := by decide +kernel",
         f"  funext pc; by_cases h : pc < {len(code)}",
         "  · exact inside ⟨pc,h⟩",
         "  · simp only [imageCode]; have big : ¬pc < raw.size := by change ¬pc < "+str(len(code))+"; exact h",
         "    have atLeast : ¬pc < 3 := by omega",
         "    simp [big, atLeast, candidate, h]"]
    return out,rows


# (starting word offset, number of instructions, entry assumptions, end State)
# Each path lemma below reduces the actual decoded sequence one instruction at a time.
def path(out, name, start, count, assumptions, end):
    args=" ".join(f"(g{i} : {s})" for i,s in enumerate(assumptions))
    out.extend([f"private theorem {name} (len n a b : Nat) {args} :",
                f"    walk candidate len {count} (.live {start//4} n a b) = {end} := by",
                "  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)"])


def generate(code):
    out,rows=model(code)
    def point(pc, n="n",a="a",b="b"):
        return f".live {pc//4} ({n}) ({a}) ({b})"
    path(out,"entry",0,3,["n ≤ len"],point(0xdc,"n","n","len"))
    path(out,"large",0xdc,2,["¬ n < 64"],point(0xe4,"n","n","64"))
    path(out,"small",0xdc,2,["n < 64"],point(0x2bc,"n","n","64"))
    path(out,"seed",0xe4,11,["16 ≤ n"],point(0x110,"n-16"))
    # Each loop body decrements before the conditional backedge. The subtraction
    # precondition excludes u64 wrap even at the largest admitted source length.
    for name,pc,end,k in (("fold",0x110,0x138,16),("longFour",0x240,0x298,4),("shortFour",0x2d0,0x328,4)):
        path(out,name+"More",pc,(end-pc)//4,[f"{k} ≤ n",f"{k-1} < n-{k}"],point(pc,f"n-{k}",f"n-{k}",str(k-1)))
        path(out,name+"Last",pc,(end-pc)//4,[f"{k} ≤ n",f"¬ {k-1} < n-{k}"],point(end,f"n-{k}",f"n-{k}",str(k-1)))
    for prefix,pc,end,target in (("reduced",0x138,0x240,0x298),("scalar",0x2bc,0x2c8,0x328)):
        path(out,prefix+"Four",pc,(end-pc)//4,["¬ n < 4"],point(end,"n","n","4"))
        path(out,prefix+"Tail",pc,(end-pc)//4,["n < 4"],point(target,"n","n","4"))
    path(out,"shortSetup",0x2c8,2,[],point(0x2d0))
    for prefix,pc in (("long",0x298),("short",0x328)):
        path(out,prefix+"Empty",pc,1,["n = 0"],point(0x350))
        path(out,prefix+"Bytes",pc,1,["n ≠ 0"],point(pc+4))
    path(out,"shortByteSetup",0x32c,2,[],point(0x334))
    for prefix,pc,end in (("long",0x29c,0x2b8),("short",0x334,0x350)):
        path(out,prefix+"ByteMore",pc,7,["1 ≤ n","n ≠ 1"],point(pc,"n-1","n","1"))
        path(out,prefix+"ByteLast",pc,7,["1 ≤ n","n = 1"],point(end,"n-1","n","1"))
    path(out,"longJump",0x2b8,1,[],point(0x350))
    path(out,"finish",0x350,2,[],".returned")

    def returns(name,pc,assumptions=""):
        out.append(f"private theorem {name} (len n a b : Nat) {assumptions} : Returns candidate len ({point(pc)}) := by")
    returns("returnNative",0x350)
    out.append("  exact ⟨2,finish ..⟩")
    returns("returnJump",0x2b8)
    out.append("  exact before _ _ _ _ _ (longJump ..) (returnNative ..)")
    def loop(name,pc,k,more,last,after,one=False):
        returns(name,pc,f"(ready : {k} ≤ n)")
        out.extend([f"  by_cases again : {'n ≠ 1' if one else str(k-1)+' < n-'+str(k)}",
                    f"  · exact before _ _ _ _ _ ({more} len n a b ready again) ({name} len (n-{k}) _ _ (by omega))",
                    f"  · exact before _ _ _ _ _ ({last} len n a b ready (by omega)) ({after} ..)",
                    "termination_by n","decreasing_by omega"])
    loop("longBytesReturn",0x29c,1,"longByteMore","longByteLast","returnJump",True)
    loop("shortBytesReturn",0x334,1,"shortByteMore","shortByteLast","returnNative",True)
    returns("shortBytesSetupReturn",0x32c,"(ready : 1 ≤ n)")
    out.append("  exact before _ _ _ _ _ (shortByteSetup ..) (shortBytesReturn _ _ _ _ ready)")
    for prefix,pc,yes in (("long",0x298,"longBytesReturn"),("short",0x328,"shortBytesSetupReturn")):
        returns(prefix+"TailReturn",pc)
        out.extend(["  by_cases empty : n = 0",f"  · exact before _ _ _ _ _ ({prefix}Empty _ _ _ _ empty) (returnNative ..)",
                    f"  · exact before _ _ _ _ _ ({prefix}Bytes _ _ _ _ empty) ({yes} _ _ _ _ (by omega))"])
    loop("longFourReturn",0x240,4,"longFourMore","longFourLast","longTailReturn")
    loop("shortFourReturn",0x2d0,4,"shortFourMore","shortFourLast","shortTailReturn")
    returns("shortSetupReturn",0x2c8,"(ready : 4 ≤ n)")
    out.append("  exact before _ _ _ _ _ (shortSetup ..) (shortFourReturn _ _ _ _ ready)")
    for prefix,pc,large,little in (("reduced",0x138,"longFourReturn","longTailReturn"),("scalar",0x2bc,"shortSetupReturn","shortTailReturn")):
        returns(prefix+"Return",pc)
        out.extend(["  by_cases low : n < 4",f"  · exact before _ _ _ _ _ ({prefix}Tail _ _ _ _ low) ({little} ..)",
                    f"  · exact before _ _ _ _ _ ({prefix}Four _ _ _ _ low) ({large} _ _ _ _ (by omega))"])
    loop("foldReturn",0x110,16,"foldMore","foldLast","reducedReturn")
    returns("seedReturn",0xe4,"(ready : 64 ≤ n)")
    out.append("  exact before _ _ _ _ _ (seed _ _ _ _ (by omega)) (foldReturn _ _ _ _ (by omega))")
    returns("sizeReturn",0xdc)
    out.extend(["  by_cases low : n < 64","  · exact before _ _ _ _ _ (small _ _ _ _ low) (scalarReturn ..)",
                "  · exact before _ _ _ _ _ (large _ _ _ _ low) (seedReturn _ _ _ _ (by omega))",
                "theorem prefixReturns (len n a b : Nat) (valid : n ≤ len) (_word : len < 2^64) :",
                "    Returns imageCode len (.live 0 n a b) := by",
                "  rw [lifted]; exact before _ _ _ _ _ (entry _ _ _ _ valid) (sizeReturn ..)"])
    return out,rows


def run(image,core,out,previous=None):
    original=crc16.run(image,core,release=True)
    entries=image.core_entries(core)
    named={f["name"]["name"]:entries[i] for i,f in enumerate(core["fns"]) if f["name"]["module"]=="literal"}
    addr,raw=named["prefix_crc"]
    waddr,wrapper=named["checksum"]
    code=words(raw)
    lines,rows=generate(code)
    require(len(rows)==original["prefix_crc"],"incorrect admitted instruction inventory")
    edge=0x134//4
    changed=code[edge] & ~(0x7ffff<<5)
    require(rows[edge]==".branch 8 68","unexpected hardware backedge")
    lines.extend([
        f"private def changedWords := raw.set! {edge} {changed}",
        "private def changed (pc : Nat) : Op := if pc < 3 ∨ (0xdc/4 ≤ pc ∧ pc < changedWords.size)",
        "  then decode pc changedWords[pc]! else .bad",
        f"private def stuck := State.live {edge} 32 32 15",
        "private theorem changedReaches : walk changed 64 25 (.live 0 64 0 0) = stuck := by decide +kernel",
        "private theorem changedSpins : step changed 64 stuck = stuck := by decide +kernel",
        "private theorem forever (k : Nat) : walk changed 64 k stuck = stuck := by",
        "  induction k with | zero => rfl | succ _ h => simpa [walk,changedSpins] using h",
        "theorem backedgeRejected : ¬ Returns changed 64 (.live 0 64 0 0) := by",
        "  rintro ⟨k,h⟩",
        "  have v : walk changed 64 (25+k) (.live 0 64 0 0) = stuck := by rw [walk_add,changedReaches,forever]",
        "  rw [Nat.add_comm 25 k,walk_add,h] at v",
        "  have stopped : walk changed 64 25 .returned = .returned := rfl",
        "  rw [stopped] at v; contradiction",
        f"private def wrapperWords : Array Nat := #{words(wrapper)}",
        "inductive CallerState where | start | loaded (n : Nat) | callee (s : State) | invalid deriving DecidableEq",
        "private def callerStep (len a b : Nat) : CallerState → CallerState",
        "  | .start => if wrapperWords[0]! = 0xf9400401 then .loaded len else .invalid",
        f"  | .loaded n => if wrapperWords[1]!/2^26 = 5 ∧ branchTarget {(waddr+4)//4} 26",
        f"      (wrapperWords[1]!%2^26) = some {addr//4} then .callee (.live 0 n a b) else .invalid",
        "  | .callee s => .callee (step imageCode len s)",
        "  | .invalid => .invalid",
        "private def callerWalk (len a b : Nat) : Nat → CallerState → CallerState",
        "  | 0,s => s | k+1,s => callerWalk len a b k (callerStep len a b s)",
        "private theorem entered (len a b : Nat) : callerStep len a b (callerStep len a b .start) = .callee (.live 0 len a b) := by rfl",
        "private theorem throughCall (len a b k : Nat) (s : State) :",
        "    callerWalk len a b k (.callee s) = .callee (walk imageCode len k s) := by",
        "  induction k generalizing s with | zero => rfl | succ k ih => exact ih _",
        "theorem checksumReturns (len a b : Nat) (valid : len < 2^64) :",
        "    ∃ k, callerWalk len a b k .start = .callee .returned := by",
        "  obtain ⟨k,h⟩ := prefixReturns len len a b (by omega) valid",
        "  refine ⟨k+2,?_⟩; change callerWalk len a b k (callerStep len a b (callerStep len a b .start)) = _",
        "  rw [entered,throughCall,h]",
        "theorem emptyPrefix : walk imageCode 0 11 (.live 0 0 0 0) = .returned := by decide +kernel",
        "theorem emptyChecksum : callerWalk 0 0 0 13 .start = .callee .returned := by decide +kernel",
        "end Norito.Release.Crc16"])
    source=(HERE/"crc16_progress.lean.inc").read_text()+"\n"+"\n".join(lines)+"\n"
    lean(out.resolve(),"Crc16Progress",source)
    report=dict(image_sha256=sha(image.data),core_identity=sha(json.dumps(core,sort_keys=True).encode()),
                obligation_sha256=sha(source.encode()),
                entries={"literal::prefix_crc":{"address":addr,"admitted_words":len(rows)},
                         "literal::checksum":{"address":waddr,"admitted_words":2}},
                domain="valid initialized nonwrapping slice with prefix <= length, supported ARM64 PMULL, valid return address",
                decreases=[16,4,1],mutation=dict(pc=addr+4*edge,original=code[edge],modified=changed,
                                                 witness_length=64,iterations="infinite"))
    report["empty_instructions"]={"literal::prefix_crc":11,"literal::checksum":13}
    if previous is not None:
        require(json.loads(previous.read_bytes())==report and sha((previous.parent/"Crc16Progress.lean").read_bytes())==report["obligation_sha256"],
                "stale CRC16 progress evidence")
    write_json(out/"progress.json",report)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image",type=Path,required=True)
    p.add_argument("--core",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    print("Proved CRC16 returns:",list(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.replay)["entries"]))
