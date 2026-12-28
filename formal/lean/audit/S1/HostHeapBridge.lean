import HostHeapEntry
import HostConditionFunction

/-! When neither extra allocator operation occurs in the declaration
    table, the mixed host execution lifts exactly. The allocation
    stock and cursor stay fixed throughout the history. -/
namespace Makoto.S1.HostReserve.Bridge
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : Machine.Memory obs} {o : Oracle} {next : Nat} {stock : List Nat}

def absent (p : Schema.Program) : Bool :=
  p.fns.all fun f => match f.intrinsic with
    | some (.Heap .BoxTryNew) | some (.Heap .VecTryReserve) => false
    | _ => true

theorem skip (ok : absent p = true) (k : StmtKind) :
    HostReserve.marked p k = false ∧ HostBox.marked p k = false := by
  cases k <;> try exact ⟨rfl,rfl⟩
  case Call dst callee args ghosts =>
    cases callee
    rename_i i
    cases idx : p.fns[i]? with
    | none => simp [HostReserve.marked,HostBox.marked,idx]
    | some g =>
      have allowed := List.all_eq_true.mp ok g (List.mem_of_getElem? idx)
      simp only [HostReserve.marked,HostBox.marked,idx,Option.bind_some]
      cases tag : g.intrinsic with
      | none => exact ⟨rfl,rfl⟩
      | some op =>
        cases op <;> try exact ⟨rfl,rfl⟩
        rename_i heap
        cases heap <;> first | exact ⟨rfl,rfl⟩ | simp [tag] at allowed

def add (next : Nat) (stock : List Nat) (s : Machine.Memory obs) : HostBox.Memory obs :=
  ⟨s,next,stock⟩

theorem effect (ok : absent p = true) (stack : Raw.Spine C) :
    effectAt cur (HostReserve.engine obs o) p f (add next stock s) stack =
    HostBox.ordinary (add next stock s) (effectAt cur (Machine.engine obs) p f s stack) := by
  match stack with
  | [] => rfl
  | .loop _ phase _ :: _ => cases phase <;> rfl
  | .block x :: _ =>
    rw [effectAt,effectAt]
    cases cur.fetch x with
    | none => rfl
    | some pair =>
      obtain ⟨stmt,rest⟩ := pair
      obtain ⟨noVec,noBox⟩ := skip ok stmt.kind
      change HostReserve.perform o p _ stmt.kind = _
      rw [HostReserve.perform,if_neg (by simp [noVec]),HostBox.perform,if_neg (by simp [noBox])]
      rfl

def liftResult (next : Nat) (stock : List Nat) :
    Machine.Result C obs → VC.Run C obs
  | .rejected why site ticks => .rejected why site ticks
  | .success out => .success ⟨out.state,add next stock out.memory,out.value,out.choices,
      out.history.map (add next stock)⟩

theorem before (r : Machine.Result C obs) (d : Machine.Change obs) :
    liftResult next stock (r.before d) =
      (liftResult next stock r).before ⟨add next stock d.data,d.advice,d.result⟩ := by
  cases r <;> rfl

/-- The only permitted discrepancy is an invalid operation in
    the original engine, and only when the caller allows it. -/
theorem compareRuns (allow : Prop)
    (step : ∀ (t : Machine.Memory obs) (ks : Raw.Spine C),
      effectAt cur (HostReserve.engine obs o) p f (add next stock t) ks =
        HostBox.ordinary (add next stock t) (effectAt cur (Machine.engine obs) p f t ks) ∨
        allow ∧ effectAt cur (Machine.engine obs) p f t ks = .error .invalid) :
    drive cur (HostReserve.engine obs o) p f b n c (add next stock s) =
      liftResult next stock (drive cur (Machine.engine obs) p f b n c s) ∨
    allow ∧ ∃ site ticks, drive cur (Machine.engine obs) p f b n c s =
      .rejected .invalid site ticks := by
  induction n generalizing c s with
  | zero => exact .inl rfl
  | succ n ih =>
    simp only [drive]
    cases spent cur b c <;> simp only [ite_true,Bool.false_eq_true,ite_false]
    case true => exact .inl rfl
    rcases step s c.live.stack with eq | ⟨allowed,bad⟩
    case inr =>
      rw [bad]
      exact .inr ⟨allowed,_,_,rfl⟩
    rw [eq]
    cases effectAt cur (Machine.engine obs) p f s c.live.stack with
    | error => exact .inl rfl
    | ok d =>
      have lifted : HostBox.ordinary (add next stock s) (.ok d) =
          .ok ⟨add next stock d.data,d.advice,d.result⟩ := rfl
      have typed : (HostReserve.engine obs o).shape p f (add next stock d.data) =
          (Machine.engine obs).shape p f d.data := rfl
      have finish (v : Raw.Full.Value) : (HostReserve.engine obs o).finish p f (add next stock d.data) v =
          (Machine.engine obs).finish p f d.data v := rfl
      simp only [lifted,typed]
      cases (Machine.engine obs).shape p f d.data <;> simp only [ite_true,Bool.false_eq_true,ite_false]
      case false => exact .inl rfl
      cases (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;> try exact .inl rfl
      · rcases ih (c := (Raw.step cur p b d.advice c).state) (s := d.data) with same | ⟨yes,site,ticks,bad⟩
        · left
          rw [before,same,ret]
        · right
          rw [bad]
          exact ⟨yes,site,ticks,rfl⟩
      · left
        simp only [finish]
        split <;> rfl

theorem exactRun (ok : absent p = true) :
    drive cur (HostReserve.engine obs o) p f b n c (add next stock s) =
      liftResult next stock (drive cur (Machine.engine obs) p f b n c s) := by
  apply Or.resolve_right (compareRuns False fun _ ks => .inl (effect ok ks))
  exact fun h => h.1

#print axioms exactRun
end Makoto.S1.HostReserve.Bridge
