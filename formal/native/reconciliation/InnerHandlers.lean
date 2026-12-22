import ObservationRows
import SystemRows
import MaskRows
import InnerExpand
import InnerChain

/-! Realize the scoped helper calls with one transfer machine. An
architectural exception entry and transaction rollback both stop the
decoder. Their final architectural states and exceptions are external. -/
namespace NiuePay.InnerHandlers
open InnerPaths InnerRequests InnerChain InnerJoin OperandMachine
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
noncomputable section

abbrev World (α : Type) := InnerSystem.State × α

variable {α : Type}

structure Ends (α : Type) where
  take : InnerSystem.Kind → Nat → BitVec 64 → Nat → Nat →
    Store (World α) → Store (World α) × Fault
  rollback : Store (World α) → Store (World α) × Fault

def write (s : Store (World α)) (next : BitVec 2) : Store (World α) :=
  {s with state := ({s.state.1 with next := next},s.state.2)}

def read (s : Store (World α)) : InnerSystem.State :=
  {s.state.1 with compatible := s.compatible}

def transfer (s : Store (World α)) (q : Request) (c : Bool) :=
  InnerSystem.transfer InnerSystem.rules (read s) c q

def sourceEnd (e : Ends α) (s : Store (World α)) :
    Option InnerSystem.Transfer → Response (World α)
  | some (.normal next) => .ok (write s next)
  | some (.assertion next loc) => .thrown (write s next) (.failed loc)
  | some (.take kind level pc iss off) =>
    let (t,f) := e.take kind level pc iss off s
    .thrown t f
  | some (.failTransaction next) =>
    let (t,f) := e.rollback (write s next)
    .thrown t f
  | none => .thrown s (.failed "unmapped system request")

def cEnd (e : Ends α) (s : Store (World α)) :
    Option InnerSystem.Transfer → Pending (World α)
  | some (.normal next) => ⟨write s next,none⟩
  | some (.assertion next loc) => ⟨write s next,some (.failed loc)⟩
  | some (.take kind level pc iss off) =>
    let result := e.take kind level pc iss off s
    ⟨result.1,some result.2⟩
  | some (.failTransaction next) =>
    let result := e.rollback (write s next)
    ⟨result.1,some result.2⟩
  | none => ⟨s,some (.failed "unmapped system request")⟩

theorem terminal (e : Ends α) (s : Store (World α)) (q : Request) :
    cEnd e s (transfer s q true) = encode (sourceEnd e s (transfer s q false)) := by
  unfold transfer
  rw [InnerSystem.paired]
  cases InnerSystem.transfer InnerSystem.rules (read s) false q with
  | none => rfl
  | some t => cases t <;> rfl

theorem next_only (e : Ends α) (s t : Store (World α)) (q : Request)
    (ok : sourceEnd e s (transfer s q false) = .ok t) :
    ∃ n, t = write s n ∧ transfer s q false = some (.normal n) := by
  cases h : transfer s q false with
  | none => simp [h,sourceEnd] at ok
  | some v =>
    cases v <;> simp [h,sourceEnd] at ok
    exact ⟨_,ok.symm,rfl⟩

def handlers (r : Registers) (e : Ends α) :=
  InnerMasks.install (InnerExpand.install r
    ⟨fun q s => sourceEnd e s (transfer s q false),
     fun q s => cEnd e s (transfer s q true)⟩)

theorem masks (m : Machine (World α)) (s : Store (World α)) (x : Site)
    (mem : x ∈ sites) (hit : x.name == "DecodeBitMasks") :
    InnerMasks.emittedValue (request m s x false).arguments =
    InnerMasks.sourceValue (request m s x false).arguments := by
  have kept : x ∈ sites.filter (fun a => a.name == "DecodeBitMasks") :=
    List.mem_filter.mpr ⟨mem,hit⟩
  rw [← InnerMasks.exact_requests] at kept
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp kept
  rw [InnerMasks.request_args]
  exact InnerMasks.agreement _ _

theorem one (m : Machine (World α)) (r : Registers) (e : Ends α)
    (s : Store (World α)) (x : Site) (mem : x ∈ sites) :
    (handlers r e).emitted (request m s x true) s =
    encode ((handlers r e).sail (request m s x false) s) := by
  rw [equal]
  generalize h : request m s x false = q
  unfold handlers InnerMasks.install
  simp only
  split
  · rename_i hit
    have name : x.name == "DecodeBitMasks" := by rw [← h] at hit; exact hit
    have same := masks m s x mem name
    rw [h] at same
    rw [same]
    cases InnerMasks.sourceValue q.arguments <;> rfl
  · unfold InnerExpand.install
    simp only
    split
    · rw [InnerExpand.answers,InnerExpand.replies]
    · exact terminal _ _ _

theorem remaining (m : Machine (World α)) (r : Registers) (e : Ends α) (decoder : String) :
    InnerObserve.Others (scope m sites decoder (handlers r e)) := by
  intro k _ i s
  unfold scope
  simp only
  cases hit : find sites decoder k i with
  | none => rfl
  | some x => exact one m r e s x (List.mem_of_find?_eq_some hit)

def machine (m : Machine (World α)) (r : Registers) (e : Ends α) (decoder : String) :=
  InnerObserve.install (scope m sites decoder (handlers r e)) InnerObserve.events

theorem implements (m : Machine (World α)) (r : Registers) (e : Ends α) (decoder : String) :
    Implements (machine m r e decoder) :=
  InnerObserve.checks _ _ InnerObserve.simple (remaining m r e decoder)

#print axioms terminal
#print axioms next_only
#print axioms masks
#print axioms one
#print axioms remaining
#print axioms implements
end
end NiuePay.InnerHandlers
