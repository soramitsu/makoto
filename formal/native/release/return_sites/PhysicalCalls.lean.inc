@imports@import LinkedReturn
import CallFrames
import Lean
namespace Norito.Release.PhysicalCalls
open Norito.Native.Flow Norito.Release.LinkCandidate Norito.Release.LinkRegister
open Norito.Release.CallFrames Norito.Release.RegisterImage Norito.Release.RegisterWrites
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
@defs@def frames : List (Entry env) := [@entries@]
def bytes := [@bytes@]
def identity (e : Entry env) := (e.f.start,e.f.finish,e.f.code)
theorem physicalFrames : frames.map identity = bytes := rfl
def inImage (e : Entry env) := e ∈ frames
theorem frameBody (owned : inImage e) : identity e ∈ bytes := by
  rw [← physicalFrames]; exact List.mem_map_of_mem owned
def safe (f : Routine) := f.code.all (fun w => ordinary w.2 (f.depth w.1)) = true
def kept : List { f : Routine // safe f } := [@kept@]
theorem linkedKept : frames.map Entry.f = kept.map Subtype.val := rfl
theorem ordinaryAt {a : Entry env} (member : inImage a) (fetch : (pc,w) ∈ a.f.code) :
    ordinary w (a.f.depth pc) = true := by
  have included : a.f ∈ frames.map Entry.f := List.mem_map_of_mem member
  rw [linkedKept] at included
  obtain ⟨v,_,equal⟩ := List.mem_map.mp included
  rw [← equal] at fetch ⊢
  exact List.all_eq_true.mp v.property (pc,w) fetch
theorem linkedOrdinaryStep (member : inImage a) (fetch : (pc,w) ∈ a.f.code)
    (keep : decode w (a.f.depth pc) = some .keep) (ds : destinations w = some outputs)
    (writes : List (Nat × W)) (regs : Nat → W) (declared : ∀ p ∈ writes, p.1 ∈ outputs)
    (edgeList : eval env a.f.start a.f.finish w ⟨pc,a.f.depth pc⟩ = some es) (edge : e ∈ es)
    (privateBytes : (a.marks pc).slot = true → nextSlot = slot) :
    Transition env a.f a.marks ⟨pc,a.f.depth pc⟩ ⟨regs 30,slot⟩ e ⟨applyWrites regs writes 30,nextSlot⟩ :=
  ordinaryTransition (ordinaryAt member fetch) keep ds writes regs declared fetch edgeList edge privateBytes
example : destinations @changed@ = some [30] ∧ ordinary @changed@ 0 = false := by decide +kernel
def refs : List (Ref env) := [@refs@]
theorem allBound : refs.all bound = true := by decide +kernel
theorem linkedReturnTarget (site : r ∈ refs) (slide oldLR : W)
    (step : dispatch r.site.word (slide + BitVec.ofNat 64 r.site.pc) oldLR = some (pc,lr))
    (returns : Trace env inImage r.dst lr finalPC) :
    (r.site.pc,r.site.word) ∈ r.src.f.code ∧ pc = slide + BitVec.ofNat 64 r.dst.f.start ∧
      finalPC = (if r.site.link then slide + BitVec.ofNat 64 r.site.pc + 4 else oldLR) :=
  physicalReturn (List.all_eq_true.mp allBound r site) slide oldLR step returns
example : checksSite @kind@ = false := by decide +kernel
example : checksSite @disp@ = false := by decide +kernel
example : bound (@index@ : Ref env) = false := by decide +kernel
example : bound (@target@ : Ref env) = false := by decide +kernel
open Lean in
run_cmd do
  for th in [``linkedReturnTarget,``frameBody,``linkedOrdinaryStep] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.PhysicalCalls
