import DataCallStoreFacts
import DataCallGenericBytes

/-! The two source indices are distinct and each checked temporary
    equals its source. Generate the separation row on the temporaries
    actually used by the projected loans. A single site covers all
    inputs and all cut points of the ordinary run. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open Generic
open Exchange (wordTy)
namespace Disjoint

def val (slot : Nat) : Term := .var (.free slot wordTy)
def facts : List Term :=
  [.bin .ne (val 1) (val 2),.bin .eq (val 3) (val 1),.bin .eq (val 4) (val 2)]
def need : Term := .bin .ne (val 3) (val 4)
def site : Site :=
  { caller := 1, site := 2, target := 0, args := loans,
    sym := symbols program caller facts, rows := [need], vector := vector caller, required := [] }

variable [Meaning] {xs : List UInt8} {i j : Nat} {b : Budget} {z : Config Window} {s : State}

theorem checked : Checked site program := by
  constructor
  · refine ⟨⟨caller,rfl,rfl,?_⟩,caller,Exchange.swap,rfl,rfl,?_⟩
    · intro ρ _ known r mem
      rw [show r = need from List.mem_singleton.mp mem]
      change ∀ h ∈ facts, h.holds program ρ at known
      rw [facts,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton,
        Term.holdsNe,Term.holdsEq,Term.holdsEq] at known
      rw [need,Term.holdsNe,known.2.1,known.2.2]
      exact known.1
    · intro op tag demand
      change some HeapOp.MemSwap = some op at tag
      cases tag; contradiction
  · intro f fn
    cases fn
    exact ⟨rfl,rfl⟩

theorem holds :
    (∀ h ∈ facts, h.holds program (valuation caller (callStore xs i j) loans)) ↔ i ≠ j := by
  rw [facts,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton,
      Term.holdsNe,Term.holdsEq,Term.holdsEq]
  change (Image.int i ≠ Image.int j ∧ Image.int i = Image.int i ∧ Image.int j = Image.int j) ↔ _
  simp [Image.int]
  omega

theorem aliases (xs : List UInt8) (i : Nat) :
    ¬ ∀ h ∈ facts, h.holds program (valuation caller (callStore xs i i) loans) :=
  fun old => holds.mp old rfl

theorem reachedFacts (ok : Input xs i j) (pc : At xs i j b z s) :
    Facts [site] program z s := by
  intro w k x next dst' target actual ghosts f g top found kind fn _ _
  cases pc <;> cases top <;> cases found <;> cases kind
  cases fn
  exact ⟨site,by simp,rfl,rfl,rfl,rfl,holds.mpr ok.apart⟩

omit [Meaning] in
theorem reached (ok : Input xs i j) {n : Nat} {c : Config Window} {t : State} (pc : At xs i j b c t)
    (ran : Live machine engine program caller b n c t z s) : At xs i j b z s := by
  induction ran with
  | here => exact pc
  | more go _ ih => exact ih (Generic.preserve ok pc go)

omit [Meaning] in
theorem certified (ok : Input xs i j) (b : Budget) (fuel : Nat) :
    (∀ q, Represents wire q ↔ q = program) ∧
    ((∃ out, entryAt 256 wire 1 (Generic.values xs i j) b fuel = .success out ∧
      Ensures program 1 (Generic.values xs i j) b fuel out ∧ Lengths program caller (Generic.values xs i j) out) ∨
    ∃ why k ticks, entryAt 256 wire 1 (Generic.values xs i j) b fuel = .rejected why k ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine StoreView.fromBytes (sites := [site]) (code := code) decoded accepted rfl rfl
    (admissible ok) ?_ ?_
  · intro u mem
    cases List.mem_singleton.mp mem
    exact checked
  intro start m begins k z t ran
  have pc := begins.2.2.1
  have first := begins.2.2.2.2
  have init : beginAt machine program 1 = some (cfg 0) := rfl
  rw [init] at pc
  rw [Generic.prepared ok] at first
  cases pc
  cases first
  exact reachedFacts ok (reached ok .begin ran)

#print axioms checked
#print axioms holds
#print axioms aliases
#print axioms reachedFacts
#print axioms certified
end Disjoint
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
