import LinkRegister

namespace Norito.Release.CallFrames
open Norito.Native.Flow Norito.Release.LinkRegister

structure Site where
  pc : Nat
  word : Nat
  dest : Nat
  link : Bool

/-- A64 B/BL immediate semantics, including wraparound and sign extension. -/
def dispatch (word : Nat) (pc oldLR : W) : Option (W × W) := do
  let opcode := bits word 26 6
  guard (opcode == 5 || opcode == 37)
  let imm := (BitVec.ofNat 26 word).signExtend 64
  return (pc + (imm <<< 2), if opcode == 37 then pc + 4 else oldLR)

def checksSite (s : Site) : Bool :=
  let opcode := bits s.word 26 6
  (opcode == (if s.link then 37 else 5)) &&
    BitVec.ofNat 64 s.pc + ((BitVec.ofNat 26 s.word).signExtend 64 <<< 2) == BitVec.ofNat 64 s.dest

theorem relocated (s : Site) (checked : checksSite s = true) (slide oldLR : W) :
    dispatch s.word (slide + BitVec.ofNat 64 s.pc) oldLR =
      some (slide + BitVec.ofNat 64 s.dest,
        if s.link then slide + BitVec.ofNat 64 s.pc + 4 else oldLR) := by
  obtain ⟨opcode,addr⟩ := Bool.and_eq_true_iff.mp checked
  have op := eq_of_beq opcode
  have targetAddr := eq_of_beq addr
  cases link : s.link <;> simp [link] at op <;>
    simp [dispatch,op,guard,BitVec.add_assoc,targetAddr]

structure Entry (env : Env) where
  f : Routine
  marks : Nat → Mark
  cert : Certified env f marks

/-- Each frame carries the exact label function proved for its linked routine. -/
inductive Trace (env : Env) (linked : Entry env → Prop) : Entry env → W → W → Prop where
  | ret {a : Entry env} (run : Run env a.f a.marks lr p v)
      (exit : Transition env a.f a.marks p v (.ret depth) u) : Trace env linked a lr u.reg
  | tail {a b : Entry env} (run : Run env a.f a.marks lr p v)
      (exit : Transition env a.f a.marks p v (.tailCall b.f.start depth) u)
      (targetLinked : linked b) (rest : Trace env linked b u.reg dest) : Trace env linked a lr dest

theorem traceEnds (trace : Trace env linked a lr dest) : dest = lr := by
  induction trace with
  | ret run exit => exact (returnToCaller (Entry.cert _) run exit).2
  | tail run exit _ _ ih => exact ih.trans (tailPreservesCaller (Entry.cert _) run exit)

structure Ref (env : Env) where
  src : Entry env
  dst : Entry env
  index : Nat
  site : Site

def bound (r : Ref env) : Bool :=
  checksSite r.site && (r.src.f.code[r.index]? == some (r.site.pc,r.site.word)) && (r.dst.f.start == r.site.dest)

theorem physicalReturn {r : Ref env} (ok : bound r = true)
    (slide oldLR : W)
    (dispatches : dispatch r.site.word (slide + BitVec.ofNat 64 r.site.pc) oldLR = some (targetPC,link))
    (returns : Trace env linked r.dst link finalPC) :
    (r.site.pc,r.site.word) ∈ r.src.f.code ∧
    targetPC = slide + BitVec.ofNat 64 r.dst.f.start ∧
    finalPC = (if r.site.link then slide + BitVec.ofNat 64 r.site.pc + 4 else oldLR) := by
  obtain ⟨both,dst⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨site,fetch⟩ := Bool.and_eq_true_iff.mp both
  have entry := eq_of_beq dst
  have fetched := eq_of_beq fetch
  have address := relocated r.site site slide oldLR
  rw [address] at dispatches
  obtain ⟨pc,lr⟩ := Prod.mk.inj (Option.some.inj dispatches)
  exact ⟨List.mem_of_getElem? fetched, entry ▸ pc.symm, (traceEnds returns).trans lr.symm⟩

end Norito.Release.CallFrames
