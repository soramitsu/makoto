import HostCellRelaySolo

/-! Compose the original transcript replay and the six precisely
    routed constructor actions. A denied allocation exits before
    any worker can occupy a slot. Two grants reach the fork. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open Constructor Constructor.Entry
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {o : Heap.Oracle} {m : Mutex.Machine}
    {tape replies : Race.Tape} {chain : Mutex.Chain} {bs : List UInt8}
    {c : Raw.Config Raw.Window} {t : Store} {x y : Point} {n k : Nat}
    {launch z child w : Start} {decl : Func} {deny accept : Post.Config}

def initial (f : Func) (c : Raw.Config Raw.Window) (t : Store)
    (o : Heap.Oracle) (replies : Race.Tape) : Point :=
  (6,origin (Transcript.input o replies) f c t)

theorem denied (dec : Decision.inspect bs = some (p,chain))
    (ok : Constructor.Echo.check p chain = true)
    (complete : Transcript.CompleteRun p chain f c t o replies)
    (no : (o 0 && o 1) = false)
    (path : Joined.Path (flow p f o m tape) (initial f c t o replies) n x) :
    Alone x ∧ n ≤ (if o 0 then 38 else 35) := by
  have front := Constructor.Echo.forced (Mutex.joined (Joined.assembled dec)) ok o m
  rw [Mutex.terminal,no] at front
  have opening := (complete.2.2 m tape).1
  cases one : o 0 with
  | false =>
    simp only [one,Bool.false_eq_true,ite_false] at front ⊢
    have fixed := opening.append (fixedSetup front 3)
    rcases split fixed (by trivial) path with ⟨lt,solo⟩|⟨j,len,after⟩
    · exact ⟨solo,by omega⟩
    rcases after.first with ⟨rfl,rfl⟩|⟨_,_,_,next,_⟩
    · exact ⟨by trivial,by omega⟩
    cases next with
    | setup step => cases step
  | true =>
    simp only [one,ite_true] at front ⊢
    have fixed := opening.append (fixedSetup front 0)
    rcases split fixed (by trivial) path with ⟨lt,solo⟩|⟨j,len,after⟩
    · exact ⟨solo,by omega⟩
    rcases after.first with ⟨rfl,rfl⟩|⟨_,_,_,next,_⟩
    · exact ⟨by trivial,by omega⟩
    cases next with
    | service step => cases step

theorem converted (dec : Decision.inspect bs = some (p,chain))
    (checked : Decision.Checked p chain launch z child decl deny accept)
    (one : o 0 = true) (two : o 1 = true) :
    Joined.Fixed (flow p f o m tape) 1
      (0,.jobs (.running (chain.finished o))) (0,.jobs (.running (incoming chain o launch))) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,input⟩ := checked.inspect
  let act := Race.service p (Prefix.action p) tape
  have before := Choices.prelude input o act
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨one,two⟩)] at before
  have first := (Choices.grantedSetup (service := act)
    (Mutex.joined (Joined.assembled dec)) one two).1
  have only := (Joined.forcedPath (f := f) (tape := tape) first).remaining
    (Joined.forcedPath before)
  refine .go ?_ (.here _)
  intro y
  constructor
  · intro next
    cases next with
    | service step =>
      cases (only _).mp (.jobs step)
      rfl
  · rintro rfl
    have move := (only _).mpr rfl
    cases move with
    | jobs step => exact .service step

theorem fork (dec : Decision.inspect bs = some (p,chain))
    (ok : Constructor.Echo.check p chain = true)
    (checked : Decision.Checked p chain launch z child decl deny accept)
    (complete : Transcript.CompleteRun p chain f c t o replies)
    (one : o 0 = true) (two : o 1 = true) :
    Joined.Fixed (flow p f o m tape) 39 (initial f c t o replies)
      (0,.jobs (.running (incoming chain o launch))) := by
  have front := Constructor.Echo.forced (Mutex.joined (Joined.assembled dec)) ok o m
  simp only [Mutex.terminal,one,two,Bool.and_self,ite_true] at front
  have opening := (complete.2.2 m tape).1
  exact (opening.append (fixedSetup front 0)).append (converted dec checked one two)

#print axioms denied
#print axioms converted
#print axioms fork
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
