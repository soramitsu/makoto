import HostHeapFinite

/-! Bodyless allocation declarations need not be absent. Reaching
    one in the host-only interpreter always rejects the run as invalid.
    Thus an admitted prefix, including a budget refusal, agrees exactly
    with the engine that implements both allocation operations. -/
namespace Makoto.S1.HostReserve.Bridge
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : Machine.Memory obs} {o : Oracle} {next : Nat} {stock : List Nat}

def declarations (p : Schema.Program) : Bool :=
  p.fns.all fun g => match g.intrinsic with
    | some (.Heap .BoxTryNew) | some (.Heap .VecTryReserve) => g.body.isNone
    | _ => true

theorem refused {i : Nat} {op : HeapOp} (all : declarations p = true)
    (idx : p.fns[i]? = some g) (tag : g.intrinsic = some (.Heap op))
    (extra : op = .BoxTryNew ∨ op = .VecTryReserve)
    (dst : Option Nat) (args : List Schema.Arg) (ghosts : List Schema.Spec) :
    Machine.perform p s (.Call dst (.Fn i) args ghosts) = .error .invalid := by
  have ok := List.all_eq_true.mp all g (List.mem_of_getElem? idx)
  have no : g.body = none := by
    rcases extra with rfl | rfl <;> simpa [tag] using ok
  have never (vs : List Raw.Full.Value) : Calls.operate op vs = none := by
    rcases extra with rfl | rfl <;> rfl
  have bad : Calls.serve p s.calls op g dst i args ghosts = .error .invalid := by
    simp only [Calls.serve,never,bind,Except.bind,must,require]
    (repeat' split) <;> try rfl
    all_goals
      rename_i eq
      split at eq <;> cases eq <;> rfl
  have heap : Calls.opOf g = some op := by simp [Calls.opOf,no,tag]
  have blocked : Calls.reach p s.calls dst i args ghosts = .error .invalid := by
    simp only [Calls.reach,idx,must,bind,Except.bind,heap,bad]
  simp only [Machine.perform,Machine.marked,idx,Option.bind_some,tag,Bool.false_eq_true,
    ite_false,Calls.perform,blocked,bind,Except.bind,must,require]
  (repeat' split) <;> try rfl
  all_goals
    rename_i eq
    split at eq <;> cases eq <;> rfl

theorem alternative (all : declarations p = true) (k : StmtKind) :
    Machine.perform p s k = .error .invalid ∨
      (HostReserve.marked p k = false ∧ HostBox.marked p k = false) := by
  cases k <;> try exact .inr ⟨rfl,rfl⟩
  case Call dst callee args ghosts =>
    cases callee
    rename_i i
    cases idx : p.fns[i]? with
    | none => right; simp [HostReserve.marked,HostBox.marked,idx]
    | some g =>
      simp only [HostReserve.marked,HostBox.marked,idx,Option.bind_some]
      cases tag : g.intrinsic with
      | none => exact .inr ⟨rfl,rfl⟩
      | some op =>
        cases op <;> try exact .inr ⟨rfl,rfl⟩
        rename_i heap
        cases heap <;> first
          | exact .inr ⟨rfl,rfl⟩
          | exact .inl (refused all idx tag (Or.inl rfl) ..)
          | exact .inl (refused all idx tag (Or.inr rfl) ..)

theorem admissibleEffect (ok : declarations p = true) (stack : Raw.Spine C) :
    effectAt cur (HostReserve.engine obs o) p f (add next stock s) stack =
      HostBox.ordinary (add next stock s) (effectAt cur (Machine.engine obs) p f s stack) ∨
      True ∧ effectAt cur (Machine.engine obs) p f s stack = .error .invalid := by
  match stack with
  | [] => exact .inl rfl
  | .loop _ phase _ :: _ => cases phase <;> exact .inl rfl
  | .block x :: _ =>
    simp only [effectAt]
    cases cur.fetch x with
    | none => exact .inl rfl
    | some pair =>
      obtain ⟨stmt,rest⟩ := pair
      rcases alternative (s := s) ok stmt.kind with blocked | ⟨noVec,noBox⟩
      · exact .inr ⟨trivial,blocked⟩
      left
      change HostReserve.perform o p _ stmt.kind = _
      rw [HostReserve.perform,if_neg (by simp [noVec]),HostBox.perform,if_neg (by simp [noBox])]
      rfl

variable {limit : Bool} {Q : Machine.Goal C} {z : VC.State}
  {a : VC.Input} {post : Machine.VC.Contract}

theorem acceptedRun (ok : declarations p = true)
    (fine : Machine.VC.accept limit Q (drive cur (Machine.engine obs) p f b n c s)) :
    drive cur (HostReserve.engine obs o) p f b n c (add next stock s) =
      liftResult next stock (drive cur (Machine.engine obs) p f b n c s) := by
  apply Or.resolve_right (compareRuns True fun _ ks => admissibleEffect ok ks)
  rintro ⟨_,site,ticks,bad⟩
  rw [bad] at fine
  exact absurd fine.1 (by decide)

theorem extendConditions (ok : declarations p = true)
    (proof : Machine.VC.generate cur p f obs b limit Q n c z.calls z.world) :
    VC.generate cur p f obs b limit (keep z.next z.stock Q) n c z := by
  apply VC.every.mpr
  intro o rs
  have valid := Machine.VC.equivalent.mp proof rs
  rw [VC.fixed]
  change VC.accept limit (keep z.next z.stock Q)
    (drive cur (HostReserve.engine obs o) p f b n c
      (add z.next z.stock ⟨z.calls,z.world,rs⟩))
  rw [acceptedRun ok valid]
  cases result : drive cur (Machine.engine obs) p f b n c ⟨z.calls,z.world,rs⟩ with
  | rejected =>
    rw [result] at valid
    exact valid
  | success =>
    rw [result] at valid
    exact ⟨valid,rfl,rfl⟩

#print axioms extendConditions
#print axioms alternative
end Makoto.S1.HostReserve.Bridge
