import SailMemory
import TrajectoryLoaded

/-! Read confinement in the loaded execution. A successful ordinary
load recovers all its bytes from the restricted input or stack memory.
This concerns every byte, not just the base of a transfer. -/
namespace NiuePay.SailMemory
open RetailDecode (Memory Registers Effect Transfer)
open Trajectory (Machine Image base memory col callee retire projected)
open Trajectory.Flat (layout)
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

variable {m : Memory} {pc w : Nat} {r : Registers} {e : Effect} {t : Transfer}

private theorem enabled {q : Prop} [Decidable q] {u : Unit} (h : (guard q : Option Unit) = some u) : q := by
  by_cases ok : q
  · exact ok
  simp [guard,ok,failure] at h

theorem consumes {p : Plan} (ok : issue r m pc p = some e)
    (hit : e.data = some t) (read : t.store = false) :
    t.address + t.bytes ≤ 2^64 ∧ gather m t.address t.bytes = some t.value := by
  simp only [issue] at ok
  obtain ⟨delta,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,result⟩ := Option.bind_eq_some_iff.mp rest
  have fits := enabled bound
  split at result
  · rename_i store
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp result
    cases ret
    cases hit
    change p.store = false at read
    rw [store] at read
    contradiction
  · obtain ⟨_,loaded,ret⟩ := Option.bind_eq_some_iff.mp result
    cases ret
    cases hit
    exact ⟨fits,loaded⟩

private theorem noBranch (br : RetailDecode.branch r pc w = some e) : e.data = none := by
  simp only [RetailDecode.branch,Option.pure_def] at br
  repeat' first
    | (cases br; rfl)
    | (obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp br; cases rest; rfl)
    | (split at br <;> try simp only [bind,Option.bind_some] at br)

theorem load (ok : RetailDecode.execute r m pc w = some e)
    (hit : e.data = some t) (read : t.store = false) :
    t.address + t.bytes ≤ 2^64 ∧ gather m t.address t.bytes = some t.value := by
  simp only [RetailDecode.execute,Option.pure_def] at ok
  split at ok
  · obtain ⟨_,op,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases ret
    rw [← transfer] at op
    exact consumes op hit read
  simp only [bind,Option.bind_some] at ok
  split at ok
  · obtain ⟨_,op,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases ret
    rw [noBranch op] at hit
    contradiction
  split at ok <;> obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok <;> cases ret <;> cases hit

def Readable (a : Nat) : Prop :=
  (base ≤ a ∧ a < base+4096) ∨
  (0x320000000 ≤ a ∧ a < 0x320000008) ∨
  (0x320002000 ≤ a ∧ a < 0x3200020c0) ∨
  (0x201f0bdc0 ≤ a ∧ a < 0x201f0bdc0 + 1000000) ∨
  (0x20285ee00 ≤ a ∧ a < 0x20285ee00 + 8000000) ∨
  (0x20385ee00 ≤ a ∧ a < 0x20385ee00 + 8000000) ∨
  (0x20485ee00 ≤ a ∧ a < 0x20485ee00 + 8000000) ∨
  (0x20585ee00 ≤ a ∧ a < 0x20585ee00 + 8000000) ∨
  (0x20685ee00 ≤ a ∧ a < 0x20685ee00 + 8000000) ∨
  (0x20785ee00 ≤ a ∧ a < 0x20785ee00 + 8000000) ∨
  (0x208f0bdc0 ≤ a ∧ a < 0x208f0bdc0 + 1000000)

def localBytes (img : Image) (x : Machine) : Memory :=
  if callee x.1.pc then memory img x.1.stack else
    SailEntry.data SailPiece00.pointer SailPiece00.header x.1.stack

theorem valid {img : Image} {x : Machine} {a b : Nat} (h : localBytes img x a = some b) :
    Readable a := by
  unfold Readable
  unfold base
  unfold localBytes at h
  split at h
  · simp only [memory,col,base] at h
    repeat' first | contradiction | split at h | omega
  · simp only [SailEntry.data,SailEntry.base] at h
    repeat' first | contradiction | split at h | omega

def Loads (e : Effect) := ∀ t : Transfer, e.data = some t → t.store = false →
  t.address + t.bytes ≤ 2^64 ∧ ∀ i, i < t.bytes → Readable (t.address+i)

theorem retired {o : Trajectory.Dispatch.Origin} {img : Image} {x y : Machine} {i : Nat}
    (ok : projected o img i x = some y) :
    ∃ e, retire i x e = some y ∧ Loads e ∧ ∀ origin extra,
      Trajectory.Flat.effect origin (layout img extra x) = some e := by
  have known : SailPath.located x.1.pc = true := by
    apply Classical.byContradiction
    intro bad
    simp [projected,guard,bad,failure] at ok
  have site := Trajectory.Dispatch.loaded known
  simp only [projected,guard,known,if_true,Option.pure_def,bind,Option.bind_some,
    Trajectory.Dispatch.faithful o _ _ site] at ok
  obtain ⟨eff,dec,h⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨eff,h,?_,?_⟩
  · intro tr data rd
    obtain ⟨limit,value⟩ := load dec data rd
    refine ⟨limit,fun j lt => ?_⟩
    obtain ⟨_,atByte,_⟩ := bytes _ _ _ _ value j lt
    exact valid (img := img) (x := x) atByte
  · intro origin extra
    unfold Trajectory.Flat.effect
    rw [show (layout img extra x).pc = x.1.pc by rfl,Trajectory.Flat.fetched known]
    simp only [bind,Option.bind_some,Trajectory.Dispatch.faithful origin _ _ site]
    apply Trajectory.Flat.extendedStep _ dec
    split
    · exact Trajectory.Flat.vector img extra x
    exact Trajectory.Flat.caller img extra x

#print axioms consumes
#print axioms load
#print axioms valid
#print axioms retired
end NiuePay.SailMemory
