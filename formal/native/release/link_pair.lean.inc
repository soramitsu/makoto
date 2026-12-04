import GuardModel
import LinkRegister

namespace Norito.Release.LinkPair
open Norito.Native.Flow Norito.Release.LinkRegister

structure Site where
  pc : Nat
  word : Nat
  depth : Nat
  load : Bool

def kind (s : Site) : Op := if s.load then .restore else .save

/-- The second 64-bit register in a pair is eight bytes above the effective address.
    Post-index writeback changes SP after accessing the old address. -/
def offset (s : Site) : W :=
  if bits s.word 23 2 == 1 then 0 else (BitVec.ofNat 7 (s.word >>> 15)).signExtend 64 <<< 3

def second (s : Site) (top : W) : W := top - BitVec.ofNat 64 s.depth + offset s + 8

def checked (s : Site) : Bool :=
  (decode s.word s.depth == some (kind s)) &&
  ((s.word &&& 0xfe407fff) == (if s.load then 0xa8407bfd else 0xa8007bfd)) &&
  (second s 0 == -8)

theorem secondAt (s : Site) (ok : checked s = true) (top : W) : second s top = top - 8 := by
  have base := eq_of_beq (Bool.and_eq_true_iff.mp ok).2
  simp only [second,BitVec.sub_eq_add_neg] at base ⊢
  rw [← base]
  simp only [BitVec.add_assoc]
  exact congrArg (top + ·) (BitVec.zero_add _).symm

structure Machine where
  lr : W
  fp : W
  mem : Guards.Memory

def project (top : W) (m : Machine) : Values := ⟨m.lr,Guards.load64 m.mem (top-8)⟩

def execute (s : Site) (top : W) (m : Machine) : Machine :=
  let b := second s top
  if s.load then ⟨Guards.load64 m.mem b,Guards.load64 m.mem (b-8),m.mem⟩
  else ⟨m.lr,m.fp,Guards.store64 (Guards.store64 m.mem (b-8) m.fp) b m.lr⟩

theorem pairProjects (s : Site) (ok : checked s = true) (top : W) (m : Machine) (arbitraryLR : W) :
    project top (execute s top m) = applyOp (kind s) arbitraryLR (project top m) := by
  cases load : s.load <;> simp [execute,kind,project,applyOp,load,secondAt s ok,Guards.load_store_self]

theorem pairTransition (site : Site) (ok : checked site = true)
    (word : (site.pc,site.word) ∈ f.code)
    (flow : eval env f.start f.finish site.word ⟨site.pc,site.depth⟩ = some es) (edge : e ∈ es)
    (top : W) (m : Machine) :
    Transition env f labels ⟨site.pc,site.depth⟩ (project top m) e (project top (execute site top m)) := by
  have dec := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have happens := pairProjects site ok top m 0
  exact .exec word dec flow edge (congrArg Values.reg happens) (fun _ => congrArg Values.slot happens)

end Norito.Release.LinkPair
