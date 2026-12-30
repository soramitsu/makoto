import HostMixedShutdownGuardsRead

/-! Check one control step using a data sample on a taken
    loop guard. A step that crosses a call or a break changes
    the active samples in the same order as the Core stack. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
variable {u : Watch} {q : Config Block} {m : Full.Store}

def Agrees (q : Config Block) (m : Full.Store) (a : Advice) :=
  ∀ l first tail, q.live.stack = .loop l .head first::tail →
    ∀ value, read m q.live.fid l.site l.cond = some value → a.condition = value.take

def Watch.check (s : Watch) (p : Schema.Program) (q : Config Block)
    (m : Full.Store) (a : Advice) : Option Watch := do
  match q.live.stack with
  | .block (x::_)::_ =>
    if locking x && !q.live.waited && a.moreTasks then return s
    else return s.change q.live.fid (plan p a x)
  | .loop l .head _::_ =>
    if a.condition then
      let previous::_ := s.here | none
      let x ← read m q.live.fid l.site l.cond
      guard (previous.next x)
      return s.take x
    else return s.pop
  | _ => return s

theorem observed (between : Bound s t) (branch : Agrees q m a)
    (hit : s.check p q m a = some u) :
    Within t q a ∧ Bound u (t.after p q a) := by
  simp only [Watch.check,Option.pure_def] at hit
  unfold Within Tokens.after
  cases stack : q.live.stack with
  | nil =>
    rw [stack] at hit
    cases hit
    exact ⟨trivial,between⟩
  | cons frame tail =>
    rw [stack] at hit
    cases frame with
    | block xs =>
      cases xs with
      | nil =>
        cases hit
        exact ⟨trivial,between⟩
      | cons x xs =>
        simp only at hit ⊢
        split at hit <;> rename_i paused
        · cases hit
          rw [if_pos paused]
          exact ⟨trivial,between⟩
        cases hit
        rw [if_neg paused]
        exact ⟨trivial,between.change _ _⟩
    | loop l phase first =>
      cases phase with
      | top | body => cases hit;exact ⟨trivial,between⟩
      | head =>
        simp only at hit ⊢
        split at hit
        · rename_i yes
          split at hit <;> try contradiction
          rename_i prior rest atHead
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hit
          obtain ⟨x,checked,_,ok,rfl⟩ := hit
          have actual := branch _ _ _ stack _ checked
          have held := between.take atHead (by simpa [guard] using ok) (actual.symm.trans yes)
          rw [yes]
          exact ⟨fun _ => held.1,held.2⟩
        rename_i no
        cases hit
        rw [Bool.eq_false_iff.mpr no]
        exact ⟨by simp,between.pop⟩

#print axioms observed
end Makoto.S1.Raw.EchoBudget.Guards
