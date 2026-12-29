import HostCellJoinedStep

/-! Transfer the proved scheduler tree, including the exit paths,
    into the same relation that starts at the parent entry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {r : Table} {x : State} {n : Nat} {bs : List UInt8}

theorem onLimit (h : Race.Ends (Race.system p tape o) n x) :
    Finishes (Step p f o tape) (.jobs (.fault .limit)) n (.jobs x) := by
  induction h with
  | limit =>
    refine .done ?_
    intro _ step
    cases step with
    | jobs move => cases move
  | progress can _ ih =>
    obtain ⟨_,next⟩ := can
    refine .move ⟨_,.jobs next⟩ ?_
    intro _ step
    cases step with
    | jobs move => exact ih _ move

theorem onExit (h : Forced (Race.system p tape o) r n x) (stop : Stopped (Race.system p tape o) x) :
    Finishes (Step p f o tape) (.jobs x) n (.jobs (.running r)) := by
  suffices carry : ∀ (a : State) (j : Nat), Forced (Race.system p tape o) r j a →
      ∀ k, Finishes (Step p f o tape) (.jobs x) k (.jobs a) →
        Finishes (Step p f o tape) (.jobs x) (j+k) (.jobs (.running r)) by
    refine carry _ _ h 0 (.done ?_)
    intro _ step
    cases step with
    | jobs go => exact stop _ go
  intro a j before
  induction before with
  | start => intro _ after; simpa using after
  | step _ unique ih =>
    intro k after
    rw [Nat.succ_add,← Nat.add_succ]
    apply ih
    refine .move ⟨_,.jobs ((unique _).mpr rfl)⟩ ?_
    intro _ step
    cases step with
    | jobs move =>
      cases (unique _).mp move
      exact after

theorem scheduled (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true) :
    Finishes (Step p f o tape) (.jobs (Decision.verdict o)) (turns o) (.jobs (.running s.firstPool)) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound inspected
  unfold Decision.verdict turns
  split
  · rename_i both
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    exact onLimit (grants inspected ok checked tape o one two)
  · rename_i no
    obtain ⟨_,input⟩ := checked.inspect
    have before := prelude input o (Race.service p (Prefix.action p) tape)
    rw [if_neg no] at before
    exact onExit before (by intro _ move; cases move)

#print axioms scheduled

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
