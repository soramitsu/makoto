import HostCellPostCountReady

/-! Compare executions at two step allowances, keeping the call depth
    fixed. A shorter execution either reproduces the entire successful
    answer or runs a prefix of its actual choices to a spent cursor.
    The rank condition rules out artificial exhaustion of driver fuel. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


open Raw (Budget Advice)
variable {C S V E : Type} {cur : Raw.Cursor C} {m : Engine S V E} {p : Schema.Program}
  {f : Func} {b d : Budget} {n k : Nat} {c : Raw.Config C} {s : S} {out : Raw.Full.Answer C S V}

private theorem sameAction (depth : b.depth = d.depth) (op : Raw.Op) :
    Raw.act cur b c op = Raw.act cur d c op := by
  cases op <;> try rfl
  simp only [Raw.act,depth]

theorem unspentStep (steps : b.steps ≤ d.steps) (depth : b.depth = d.depth)
    (ok : spent cur b c = false) (a : Advice) :
    Raw.step cur p d a c = Raw.step cur p b a c := by
  unfold Raw.step
  unfold spent at ok
  cases top : c.live.stack with
  | nil => rfl
  | cons h k =>
    rw [top] at ok
    cases h with
    | block x =>
      cases found : cur.fetch x with
      | none => simp only [Raw.dispatch,found,Raw.fetch]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at ok
        simp only [Raw.dispatch,found,Raw.fetch,show ¬ c.ticks+1 > b.steps by omega,
          show ¬ c.ticks+1 > d.steps by omega,if_false,sameAction depth]
    | loop l phase first =>
      cases phase <;> try rfl
      simp only [decide_eq_false_iff_not] at ok
      simp only [Raw.dispatch,Raw.phaseStep,show ¬ c.ticks+1 > b.steps by omega,
        show ¬ c.ticks+1 > d.steps by omega,if_false]

def Enough (cur : Raw.Cursor C) (p : Schema.Program) (b : Budget) (c : Raw.Config C)
    (n : Nat) : Prop :=
  0 < n ∧ ∀ a, (Raw.step cur p b a c).status = .running →
    Raw.rank b (Raw.step cur p b a c).state + 1 < n

theorem enough (h : Raw.rank b c < n) : Enough cur p b c n := by
  refine ⟨by omega,fun a run => ?_⟩
  have smaller := Raw.decreases cur p b a c (by rw [run]; rfl)
  omega

def Cut (cur : Raw.Cursor C) (p : Schema.Program) (b : Budget) (c : Raw.Config C)
    (xs : List Advice) (result : Raw.Full.Outcome C S V E) (limit : E) : Prop :=
  ∃ before rest z, xs = before ++ rest ∧ Raw.run cur p b c before = (.running,z) ∧
    spent cur b z = true ∧ result = .rejected limit (place cur z.live.stack) (z.ticks+1)

theorem shorten (steps : b.steps ≤ d.steps) (depth : b.depth = d.depth)
    (fuel : Enough cur p b c n) (ran : drive cur m p f d k c s = .success out) :
    drive cur m p f b n c s = .success out ∨
    Cut cur p b c out.choices (drive cur m p f b n c s) m.limit := by
  induction k generalizing c s out n with
  | zero => contradiction
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ fuel.1)
    | succ n =>
      rw [drive] at ran ⊢
      dsimp only at ran ⊢
      cases free : spent cur b c with
      | true =>
        exact .inr ⟨[],out.choices,c,rfl,rfl,free,rfl⟩
      | false =>
        simp only [Bool.false_eq_true,if_false]
        split at ran <;> try contradiction
        split at ran <;> try contradiction
        rename_i reply eff
        rw [unspentStep (p := p) steps depth free reply.advice] at ran
        split at ran <;> try contradiction
        rename_i shape
        rw [if_pos shape]
        split at ran <;> try contradiction
        · rename_i running none
          cases next : drive cur m p f d k (Raw.step cur p b reply.advice c).state reply.data with
          | rejected => rw [next] at ran; contradiction
          | success tail =>
            rw [next] at ran
            cases ran
            dsimp only
            have h := enough (cur := cur) (p := p) (Nat.lt_of_succ_lt_succ (fuel.2 _ running))
            rcases ih h next with done|⟨before,rest,z,path,live,spent',cut⟩
            · rw [done]; exact .inl rfl
            · refine .inr ⟨reply.advice::before,rest,z,?_,?_,spent',?_⟩
              · simp only [List.cons_append,path]
              · rw [Raw.run]
                simp only [running,Raw.continuing,if_true,live]
              · rw [cut]; rfl
        · rename_i value returned some
          split at ran <;> try contradiction
          rename_i closed
          simp only [closed,if_true]
          exact .inl ran

#print axioms unspentStep
#print axioms shorten
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
