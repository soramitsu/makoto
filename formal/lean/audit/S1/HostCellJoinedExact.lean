import HostCellJoinedFixed

/-! Determine the first switch from two adjacent search depths.
    The same prefix applies to every allocation oracle and worker tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {r : Table} {x : State} {n : Nat} {bs : List UInt8}
    {c : Ctrl} {m : World} {q : Start} {t : Store}

theorem independentNext (plain : independent p c.live.stack = true) :
    next p f o c m = next p f grant c m := by
  have same (k : Raw.Spine Raw.Window) (good : independent p k = true) :
      effectAt Raw.machine (generic o) p f m k = effectAt Raw.machine (generic grant) p f m k := by
    cases k with
    | nil => rfl
    | cons a tail =>
      cases a with
      | loop l ph first => cases ph <;> rfl
      | block w =>
        cases eq : Raw.machine.fetch w with
        | none => simp only [effectAt,eq]
        | some pair =>
          obtain ⟨stmt,rest⟩ := pair
          simp only [independent,eq,Bool.and_eq_true,Bool.not_eq_true'] at good
          simp only [effectAt,eq,generic,HostReserve.engine,HostReserve.perform,good.1,
            Bool.false_eq_true,ite_false,HostBox.perform,good.2]
  unfold next
  rw [same _ plain]
  rfl

theorem single : ∀ z, Step p f o tape (.core c m) z ↔ z = next p f o c m := by
  intro z
  constructor
  · intro go
    cases go
    rfl
  · rintro rfl
    exact .core

theorem exactSwitch (hit : seek p f (n+1) c m = some q)
    (short : seek p f n c m = none) :
    Fixed (Step p f o tape) (n+1) (.core c m) (.jobs (.running (Mutex.initial q))) := by
  induction n generalizing c m with
  | zero =>
    obtain ⟨k,lt,run⟩ := (sought hit o).trace
    have : k = 0 := by omega
    subst k
    cases run
    refine .go single ?_
    rw [(switch (sought hit o)).2]
    exact .here _
  | succ n ih =>
    rw [seek] at hit short
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true'] at hit
    obtain ⟨_,⟨plain,room⟩,hit⟩ := hit
    rw [plain,room] at short
    simp only [Bool.not_false,Bool.and_self,Option.bind_eq_bind] at short
    split at hit <;> try contradiction
    · rename_i bad
      rw [bad] at short
      have impossible : some q = none := hit.symm.trans short
      contradiction
    · rename_i d did
      rw [did] at short
      simp only [Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
        Option.isNone_iff_eq_none] at hit
      obtain ⟨_,⟨⟨shape,go⟩,empty⟩,later⟩ := hit
      simp [shape,go,empty,guard] at short
      refine .go single ?_
      rw [independentNext plain]
      simp only [next,room,Bool.false_eq_true,ite_false,did,shape,go,empty,
        Option.isNone_none,decide_true,Bool.and_self,ite_true]
      exact ih later short

#print axioms exactSwitch

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
