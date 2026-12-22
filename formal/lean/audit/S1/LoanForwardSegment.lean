import LoanForwardEffect

/-! A region of local stores is read against the original command list.
The checker computes its live slots, name scope and ordered updates. -/
namespace Makoto.S1.Loans.Nested.Borrow.Forward
open Sequence Lengths Lengths.Calls
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Segment where
  scope : Scope
  live : Domain
  actions : Script

def region (ts : Table) (f : Proc) : Scope → Domain → List Edit → Option Segment
  | σ,live,[] => some ⟨σ,live,[]⟩
  | σ,live,e::rest => do
    guard (e.pass ts f σ live)
    let a ← change e
    let tail ← region ts f (σ.bump e.place.root) (extend live e) rest
    return {tail with actions := a::tail.actions}

def localPart (ts : Table) (f : Proc) (tickets : TableAt)
    (σ : Scope) (live : Domain) (xs : Regions.Core.Locals) : Option Segment := do
  region ts f σ live (← parseEdits tickets xs)

variable {ts : Table} {f : Proc} {s : Frame} {σ : Scope} {live : Domain}
  {es : List Edit} {seg : Segment} {xs : Regions.Core.Locals} {table : TableAt}

theorem regionRun (ok : region ts f σ live es = some seg)
    (typed : Valid ts f.slots s) (domain : occupied s = live) :
    ∃ t, scan ts f.slots f.formals (instructions es) s = some t ∧
      occupied t = seg.live ∧ t 0 = effect seg.actions (s 0) := by
  induction es generalizing σ live s seg with
  | nil => cases ok; exact ⟨s,rfl,domain,rfl⟩
  | cons e rest ih =>
    rw [region] at ok
    obtain ⟨_,pass,read⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,author,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,accept,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp only [guard] at pass
    split at pass <;> try contradiction
    rename_i yes
    obtain ⟨mid,first,second,v,occ,update⟩ := next yes author typed domain
    obtain ⟨t,done,post,wrote⟩ := ih accept v occ
    refine ⟨t,?_,post,?_⟩
    · simp only [instructions,scan,first,second,Option.bind,done]
    · rw [wrote,update]
      rfl

def empty : Oracle := fun _ _ => none

theorem emptyRun (i : Nat) :
    Calls.run ts f (empty i) xs s = scan ts f.slots f.formals xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨n,cmd⟩
    simp only [Calls.run,empty,runOne,scan]
    exact congrArg _ (funext fun _ => ih)

theorem segment (i : Nat) (ok : localPart ts f table σ live xs = some seg)
    (typed : Valid ts f.slots s) (domain : occupied s = live) :
    ∃ t, Calls.run ts f (empty i) xs s = some t ∧ Valid ts f.slots t ∧
      Returns f.formals s t ∧ occupied t = seg.live ∧ t 0 = effect seg.actions (s 0) := by
  obtain ⟨_,parsed,accept⟩ := Option.bind_eq_some_iff.mp ok
  cases exactEdits parsed
  obtain ⟨t,ran,live',post⟩ := regionRun accept typed domain
  obtain ⟨_,valid,keep⟩ := scanned typed ran i
  exact ⟨t,(emptyRun i).trans ran,valid,keep.returns,live',post⟩

end Makoto.S1.Loans.Nested.Borrow.Forward
