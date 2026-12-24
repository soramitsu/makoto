import CoreVCMixedMachine
import BorrowSequenceCore

/-! Call sites are chosen by the scalar machine. A route gives a loan plan
from the current array procedure and the scalar callee and arguments.
Unlike ranked calls inside a borrowed procedure, reborrows spanning scalar
computation can revisit the same procedure arbitrarily often. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Route := Nat → Nat → List Int → Mixed.Plan

/-- Check target, separation, access and vacancy on inputs only. A borrower
may reborrow, copy and pass constants, but cannot consume parameters needed
when it later executes its own body. -/
def accepts (d : Sequence.Env) (f child : Proc) (q : Mixed.Plan) (s : Frame) : Bool :=
  targets (ctx d.toWorld f child) q s && protects f.formals q &&
  matchesFormals q.loans child.formals && q.formals.all (fun j => child.parameters.contains j) &&
  available child (arguments q s) && f.parameters.all (fun i => !q.moved i) &&
  q.loans.all (fun l => f.parameters.contains l.place.root)

structure Prepared (d : Sequence.Env) (f child : Proc) (q : Mixed.Plan) (s : Frame) : Prop where
  bound : Checked (ctx d.toWorld f child) q s
  guarded : protects f.formals q = true
  modes : matchesFormals q.loans child.formals = true
  ready : Starts d.toWorld child (arguments q s)
  stays : ∀ i ∈ f.parameters, Mixed.caller s q i = s i
  localRoot : ∀ l ∈ q.loans, l.place.root ∈ f.parameters

variable {d : Sequence.Env} {f g : Proc} {q : Mixed.Plan} {s t out : Frame}

theorem prepare (start : Starts d.toWorld f s) (gate : accepts d f g q s = true) :
    Prepared d f g q s := by
  simp only [accepts,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨⟨⟨bind,protectedSlots⟩,aligned⟩,covered⟩,availableSlots⟩,stays⟩,roots⟩ := gate
  have check := checked bind
  refine ⟨check,protectedSlots,aligned,?_,?_,?_⟩
  · obtain ⟨all,needed⟩ := Bool.and_eq_true_iff.mp availableSlots
    refine ⟨check.typed start.valid,fun j mem => ?_,?_,?_⟩
    · exact Option.isSome_iff_exists.mp (List.all_eq_true.mp all j mem)
    · intro j miss
      exact check.bindings.2.untouched j
        (fun mem => miss (by simpa using List.all_eq_true.mp covered j mem))
    · intro j mem
      have h := List.all_eq_true.mp needed j mem
      split at h
      · exact ⟨_,_,‹_›⟩
      · contradiction
  · intro i mem
    have noMove : q.moved i = false := by simpa using List.all_eq_true.mp stays i mem
    simp [Mixed.caller,noMove]
  · intro l mem
    simpa using List.all_eq_true.mp roots l mem

/-- Stronger than preservation of loaned slots alone. Every parameter
remains live, including positive lengths, and all local slots stay vacant
while the scalar stack operates. -/
theorem Prepared.resume (h : Prepared d f g q s) (start : Starts d.toWorld f s)
    (post : Valid d.types g.slots out) (kept : Returns g.formals (arguments q s) out) :
    ∃ t, Starts d.toWorld f t ∧ Returns f.formals s t ∧ Return q s out t := by
  have replies := (h.bound.replies post (kept.reindex h.modes)).1
  obtain ⟨t,valid,ret,back⟩ := respond h.bound start.valid h.guarded post (kept.reindex h.modes)
  obtain ⟨_,_,_,snap⟩ := Mixed.prepared h.bound.bindings.1
  have shape := restoreShape (pending snap replies) back.completed.actions.restores
  refine ⟨t,⟨valid,?_,?_,?_⟩,ret,back⟩
  · intro i mem
    obtain ⟨x,input⟩ := start.live i mem
    obtain ⟨y,live,_⟩ := shape i x ((h.stays i mem).trans input)
    exact ⟨y,live⟩
  · intro i miss
    have protectedSlot' : protectedSlot q.loans i :=
      fun l mem _ eq => miss (eq.symm ▸ h.localRoot l mem)
    rw [restore_frame back.completed.actions.restores protectedSlot']
    simp [Mixed.caller,start.vacant _ miss]
  · intro i mem
    obtain ⟨x,xs,input⟩ := start.positive i mem
    have live : i ∈ f.parameters := by
      by_cases miss : i ∈ f.parameters
      · exact miss
      rw [start.vacant _ miss] at input
      contradiction
    obtain ⟨y,present,size⟩ := shape i _ ((h.stays i live).trans input)
    obtain ⟨ys,rfl,len⟩ := size (x :: xs) rfl
    cases ys with
    | nil => simp at len
    | cons => exact ⟨_,_,present⟩

/-- The only interface obligation between the two components concerns
admitted scalar calls and initial borrower frames. No future trace, reply,
execution depth, memory forecast or success of write-back is assumed. -/
def Compatible (p : Schema.Program) (d : Sequence.Env) (route : Route) (allow : Nat → Prop) :=
  ∀ i f, allow i → d.lookup i = some f → ∀ s, Starts d.toWorld f s →
  ∀ j xs, Machine.Valid p (.push j xs) →
    let q := route i j xs
    allow q.id ∧ ∃ g, d.lookup q.id = some g ∧ accepts d f g q s = true

theorem identity (ls : List Loan) (s : Frame) : Returns ls s s :=
  ⟨fun _ _ _ seen => ⟨_,seen,unchanged⟩,fun _ _ _ => rfl⟩

#print axioms prepare
#print axioms Prepared.resume
end Makoto.S1.Loans.Nested.Borrow.Joint
