import CallParentStep
import HostEngine

/-! Suspending the parent changes neither a host request nor the
    consumed reply. Only the final return invokes the parent. -/
namespace Makoto.S1.HostLive.Machine.Nest
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev Parent := Calls.Nest.Parent
variable {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind} {s : Memory obs}
  {d : Machine.Change obs} {e : Calls.Change} {o : Schema.Operand} (up : Parent)

def lift (up : Parent) (s : Memory obs) : Memory obs :=
  {s with calls := Calls.Nest.join up s.calls}

def extended (up : Parent) (d : Machine.Change obs) : Machine.Change obs :=
  {d with data := lift up d.data}

def mapped (p : Schema.Program) (up : Parent) (d : Machine.Change obs) :
    Except Raw.Full.Fault (Machine.Change obs) :=
  match d.result with
  | none => .ok (extended up d)
  | some v =>
    ordinary d.data (Calls.answer p (Calls.Nest.join up d.data.calls) d.data.calls.live.store v)

theorem performed (ok : perform p s k = .ok d) :
    perform p (lift up s) k = mapped p up d := by
  unfold perform at ok ⊢
  split at ok
  · rename_i is
    rw [if_pos is]
    have same : check p (lift up s).calls k = check p s.calls k := rfl
    rw [same]
    split at ok <;> try contradiction
    rename_i g a got
    change (match HostLive.step p g k obs s.calls.live.store s.world (s.tape 0 a).val with
      | none => .error Raw.Full.Fault.invalid
      | some (t,w) => .ok {data := ⟨put (lift up s).calls t,w,tail s.tape⟩} : Except Raw.Full.Fault (Machine.Change obs)) = _
    split at ok <;> try contradiction
    rename_i t w ran
    rw [ran]
    cases ok
    rfl
  · rename_i is
    rw [if_neg is]
    unfold ordinary at ok
    split at ok <;> try contradiction
    rename_i e ran
    cases ok
    change ordinary (lift up s) (Calls.perform p (Calls.Nest.join up s.calls) k) = _
    rw [Calls.Nest.performing up ran]
    unfold Calls.Nest.mapReply mapped
    obtain ⟨t,adv,result⟩ := e
    cases result with
    | none => rfl
    | some x =>
      dsimp only
      cases Calls.answer p (Calls.Nest.join up t) t.live.store x <;> rfl

theorem branched (ok : ordinary s (Calls.branch s.calls o) = .ok d) :
    ordinary (lift up s) (Calls.branch (lift up s).calls o) = mapped p up d := by
  unfold ordinary at ok
  split at ok <;> try contradiction
  rename_i e ran
  cases ok
  obtain ⟨none,go⟩ := Calls.Nest.branching up ran
  change ordinary (lift up s) (Calls.branch (Calls.Nest.join up s.calls) o) = _
  rw [go]
  cases e
  cases none
  rfl

theorem effect {C : Type} {cur : Raw.Cursor C} {stack : Raw.Spine C}
    (ok : effectAt cur (engine obs) p f s stack = .ok d) :
    effectAt cur (engine obs) p g (lift up s) stack = mapped p up d := by
  cases stack with
  | nil => contradiction
  | cons head rest =>
    cases head with
    | block w =>
      simp only [effectAt] at ok ⊢
      cases found : cur.fetch w with
      | none => rw [found] at ok;cases ok;rfl
      | some pair =>
        obtain ⟨x,next⟩ := pair
        rw [found] at ok
        exact performed up ok
    | loop l phase b =>
      cases phase with
      | head => exact branched up ok
      | top | body => cases ok; rfl

end Makoto.S1.HostLive.Machine.Nest
