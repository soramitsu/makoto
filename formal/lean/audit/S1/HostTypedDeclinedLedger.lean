import HostTypedDeclinedPath

/-! The rejected child neither reads input nor returns any of the moved
    values. All their names remain retired even after arbitrary successful
    local execution through the parent return. -/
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

theorem returned {a : Raw.Advice} (ok : (Raw.step cur p b a cfg).status = .returned) :
    (Raw.step cur p b a cfg).state.ticks ≤ b.steps := by
  unfold Raw.step at ok ⊢
  cases stack : cfg.live.stack with
  | nil => simp [stack,Raw.dispatch,Raw.stop] at ok
  | cons h t =>
    rw [stack] at ok
    cases h with
    | loop l phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] at ok <;>
        (repeat' split at ok) <;> contradiction
    | block w =>
      simp only [Raw.dispatch,Raw.fetch] at ok ⊢
      split at ok <;> try contradiction
      rename_i stmt after found
      split at ok <;> try contradiction
      rename_i quiet
      split at ok <;> try contradiction
      rename_i room
      rw [if_neg quiet,if_neg room]
      have paid := Nat.le_of_not_gt room
      cases Raw.plan p a stmt <;> simp only [Raw.act,Raw.stop,Raw.moving,Raw.Config.set] <;>
        (repeat' split) <;> exact paid

theorem bound {xs : List Raw.Advice} (ok : Raw.run cur p b cfg xs = (.returned,mid)) :
    mid.ticks ≤ b.steps := by
  induction xs generalizing cfg with
  | nil => simp [Raw.run] at ok
  | cons a xs ih =>
    rw [Raw.run] at ok
    split at ok
    · exact ih ok
    obtain ⟨done,rfl⟩ := Prod.mk.inj ok
    exact returned done

theorem Path.balanced (path : Path cur p f b x grant cfg mid s m tr n slot)
    (ran : Raw.Full.drive cur Calls.engine p f b j (next cur p b mid) m = .success out) :
    (Spawn.decline tr).input = s.input ∧
    Calls.engine.gone (Spawn.decline tr) =
      tr.args.flatMap Raw.Full.Value.owners ++ Calls.engine.gone s ∧
    Raw.Full.valid Calls.engine p f (Spawn.decline tr) m ∧
    Raw.Full.Correct cur Calls.engine p f b (next cur p b mid) m out ∧
    Raw.Full.final Calls.engine p f s out.memory out.value ∧
    (tr.args.flatMap Raw.Full.Value.owners ++ Calls.engine.gone s) <:+
      Calls.engine.gone out.memory ∧ out.state.ticks ≤ b.steps := by
  have site := (Spawn.checked path.read).toCaptured
  obtain ⟨shape,_,input,_,gone,books,distinct⟩ := Spawn.declined site
  have prior : Calls.engine.gone tr.parent = Calls.engine.gone s := by
    rw [site.parent.update]
    simp only [Calls.engine,Calls.State.acts,Spawn.after,List.flatMap_cons,site.parent.retired]
  rw [prior] at gone
  have capture : Raw.Full.valid Calls.engine p f s (Spawn.decline tr) :=
    ⟨shape,books,distinct,⟨_,gone.symm⟩⟩
  have live := (Raw.Full.preserved Calls.lawful path.early.live shape distinct).1
  have ok := Raw.Full.correct Calls.lawful live.2.2.1 ran
  have final := Raw.Full.ended live ok.2.2.2.1
  refine ⟨input,gone,live,ok,Raw.Full.ended capture final,?_,bound ok.2.1⟩
  rw [← gone]
  exact final.2.2.2.2

#print axioms returned
#print axioms bound
#print axioms Path.balanced
end Makoto.S1.Cooperative.Network.Typed.Declined
