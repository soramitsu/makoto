import HostTypedDeclinedLedger

/-! One common reply trace, including the failure of the fork, the
    selected None arm and all choices through the parent return. -/
namespace Makoto.S1.Cooperative.Network.Typed.Declined
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg mid : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s m : Calls.State} {tr : Spawn.Transfer} {slot n j : Nat} {grant : Bool}
    {codes : Codes Raw.Full.Value}


variable {out : Raw.Full.Answer C Calls.State Raw.Full.Value}

def replies (grant : Bool) (xs : List Raw.Advice) (out : Raw.Full.Answer C Calls.State Raw.Full.Value) :=
  trace grant xs ++ supply unit out.value out.choices

theorem Path.replayed (path : Path cur p f b x grant cfg mid s m tr n slot)
    (ran : Raw.Full.drive cur Calls.engine p f b j (next cur p b mid) m = .success out)
    (code : Codes Raw.Full.Value) :
    ∃ xs : List Raw.Advice, xs.length = n ∧
      run cur p b code x (replies grant xs out) =
        finished code (notified x) x.stack out.value out.state.ticks ∧
      run Raw.source p b code (Network.observe cur x) (replies grant xs out) =
        finished code (notified x) (Network.observe cur x).stack out.value out.state.ticks := by
  obtain ⟨xs,len,prefixResult⟩ := path.replay code
  have done := segment Calls.lawful (plain _ _ _) ran code (notified x) x.stack unit path.live
  have all : run cur p b code x (replies grant xs out) =
      finished code (notified x) x.stack out.value out.state.ticks := by
    unfold run at done prefixResult ⊢
    rw [replies,List.foldl_append,prefixResult]
    exact done
  refine ⟨xs,len,all,?_⟩
  rw [← Network.execution,all]
  simp only [Network.observe,finished]
  congr 1
  funext i
  split <;> rfl

def Exits (x y : System C Raw.Full.Value) (v : Raw.Full.Value) (ticks : Nat) :=
  y.pool.stop = .returned v ∧ y.pool.spent = ticks ∧
    y.pool.next = x.pool.next ∧ y.pool.log = (1,.handle none) :: x.pool.log ∧
    y.stack 1 = none ∧ ∀ i, i ≠ 1 → y.stack i = x.stack i

theorem complete {x : System C Raw.Full.Value} (main : x.pool.current.id = 1)
    (v : Raw.Full.Value) (ticks : Nat) (code : Codes Raw.Full.Value) :
    Exits x (finished code (notified x) x.stack v ticks) v ticks := by
  simp [Exits,finished,notified,finish,Network.answer,main]
  exact fun _ ne eq => False.elim (ne eq)

theorem completed (path : Path cur p f b x grant cfg mid s m tr n slot)
    (main : x.pool.current.id = 1)
    (ran : Raw.Full.drive cur Calls.engine p f b j (next cur p b mid) m = .success out)
    (code : Codes Raw.Full.Value) :
    (Spawn.decline tr).input = s.input ∧
    Raw.Full.final Calls.engine p f s out.memory out.value ∧
    (tr.args.flatMap Raw.Full.Value.owners ++ Calls.engine.gone s) <:+
      Calls.engine.gone out.memory ∧ out.state.ticks ≤ b.steps ∧
    ∃ xs : List Raw.Advice, xs.length = n ∧
      Exits x (run cur p b code x (replies grant xs out)) out.value out.state.ticks ∧
      Exits (Network.observe cur x)
        (run Raw.source p b code (Network.observe cur x) (replies grant xs out))
        out.value out.state.ticks := by
  obtain ⟨input,_,_,_,final,gone,paid⟩ := path.balanced ran
  obtain ⟨xs,len,one,two⟩ := path.replayed ran code
  refine ⟨input,final,gone,paid,xs,len,?_⟩
  rw [one,two]
  exact ⟨complete main _ _ code,complete (x := Network.observe cur x) main _ _ code⟩

#print axioms Path.replayed
#print axioms complete
#print axioms completed
end Makoto.S1.Cooperative.Network.Typed.Declined
