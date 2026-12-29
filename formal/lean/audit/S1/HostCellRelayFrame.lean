import HostCellRelayStep

/-! Track a worker activation under arbitrary intervening calls.
    A successful return from a nested activation must recover the
    actual paused frame, including the position in the worker's loop. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw FixedSlots SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {id i : Nat} {t : Table Handle}
    {c z : Config Window} {b : Budget} {a : Advice} {keep : List (Raw.Frame Window)}

def Motion (c : Config Window) (e : Event Window) : Prop :=
  e.status = .running →
  match e.mark with
  | .call | .descend => ∃ fr, e.state.saved = fr::c.saved ∧ fr.fid = c.live.fid
  | .ret => c.saved = e.state.live::e.state.saved
  | _ => e.state.saved = c.saved ∧ e.state.live.fid = c.live.fid

private theorem acts {u : Config Window} (frames : u.saved = c.saved)
    (current : u.live.fid = c.live.fid) (op : Raw.Op) : Motion c (Raw.act machine b u op) := by
  cases op <;> simp only [Motion,Raw.act,stop,moving,Config.set]
  all_goals (repeat' split) <;> intro running <;> try contradiction
  all_goals first
    | exact ⟨frames,current⟩
    | exact ⟨_,congrArg _ frames,current⟩
    | rw [← frames]; assumption

theorem motion (p : Schema.Program) (b : Budget) (a : Advice) (c : Config Window) :
    Motion c (Raw.step machine p b a c) := by
  rw [Raw.step]
  cases c.live.stack with
  | nil => intro run; contradiction
  | cons y k =>
    cases y with
    | block w =>
      simp only [Raw.dispatch]
      cases machine.fetch w with
      | none => exact fun _ => ⟨rfl,rfl⟩
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [Raw.fetch]
        split
        · intro run; contradiction
        dsimp only
        split
        · intro run; contradiction
        exact acts rfl rfl _
    | loop l phase _ =>
      cases phase <;> simp only [Raw.dispatch,phaseStep]
      all_goals (repeat' split) <;> first | exact fun _ => ⟨rfl,rfl⟩ | intro run; contradiction

inductive Watching (p : Schema.Program) (f : Func) (id : Nat) (keep : List (Raw.Frame Window))
    (t : Table Handle) (c : Config Window) : Prop where
  | here (who : c.live.fid = id) (tail : c.saved = keep) (scope : FixedSlots.Active p f t c.live.stack)
  | below (pre : List (Raw.Frame Window)) (fr : Raw.Frame Window)
      (saved : c.saved = pre ++ fr::keep) (who : fr.fid = id) (scope : FixedSlots.Active p f t fr.stack)

theorem Watching.exposed (h : Watching p f id keep t c) (depth : c.saved.length ≤ keep.length) :
    c.live.fid = id ∧ c.saved = keep ∧ FixedSlots.Active p f t c.live.stack := by
  cases h with
  | here who tail scope => exact ⟨who,tail,scope⟩
  | below pre fr saved _ _ =>
    simp only [saved,List.length_append,List.length_cons] at depth
    omega

theorem Watching.continues {h : Handle} (now : Watching p f id keep t c)
    (held : t i = some h)
    (clean : c.live.fid = id → pending f c.live.stack = none)
    (moving : (Raw.step machine p b a c).status = .running) :
    Watching p f id keep t (Raw.step machine p b a c).state := by
  let e := Raw.step machine p b a c
  have shape := motion p b a c moving
  cases now with
  | here who tail scope =>
    have next := FixedSlots.advance (c := c) scope b a
    rw [clean who,Preserved,moving] at next
    simp only [update] at next
    cases mark : e.mark <;> rw [show (Raw.step machine p b a c).mark = _ from mark] at next shape
    all_goals first
      | exact .here (shape.2.trans who) (shape.1.trans tail) next.2
      | obtain ⟨fr,saved,atId⟩ := shape
        obtain ⟨_,up,atTop⟩ := next.2.2
        rw [saved] at up
        cases up
        exact .below [] fr (by simpa [tail] using saved) (atId.trans who) atTop
      | have empty := next.2.2 i
        rw [held] at empty
        contradiction
  | below pre fr saved who scope =>
    cases mark : e.mark <;> rw [show (Raw.step machine p b a c).mark = _ from mark] at shape
    all_goals first
      | exact .below pre fr (shape.1.trans saved) who scope
      | obtain ⟨caller,next,_⟩ := shape
        exact .below (caller::pre) fr (by rw [next,saved];rfl) who scope
      | rw [saved] at shape
        cases pre with
        | nil =>
          obtain ⟨eq,tail⟩ := List.cons.inj shape
          exact .here (eq.symm ▸ who) tail.symm (eq.symm ▸ scope)
        | cons a pre =>
          exact .below pre fr (List.cons.inj shape).2.symm who scope

#print axioms motion
#print axioms Watching.exposed
#print axioms Watching.continues
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
