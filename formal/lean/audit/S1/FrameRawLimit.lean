import FrameRawHistory

/-! A finite observation gives the history premise of the equivalence.
    No statement predicate or assumptions about the intermediate slots
    are needed. Conversely, the original clock suffices for replay. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open RuntimeRefinement

def verdict (p : Program) : Nat → Storage.Machine → Option (Nat × Bool)
  | _, .returned n (.flag b) _ => some (n,b)
  | fuel+1, .active n stack => do verdict p fuel (← next p (.active n stack))
  | _, _ => none

theorem completed {p : Program} {f : TypedFn} {fuel ticks : Nat} {x : Storage.Machine}
    (hit : verdict p fuel x = some (ticks,true)) : Terminates (driver p f) x := by
  induction fuel generalizing x with
  | zero =>
    cases x with
    | active => cases hit
    | returned n v out =>
      cases v with
      | flag b =>
        cases Option.some.inj hit
        exact .endAt ⟨_,_,rfl⟩
      | _ => cases hit
  | succ fuel ih =>
    cases x with
    | active n frames =>
      simp only [verdict,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨y,go,done⟩ := hit
      exact .next (.inr go) (ih done)
    | returned n v out =>
      cases v with
      | flag b =>
        cases Option.some.inj hit
        exact .endAt ⟨_,_,rfl⟩
      | _ => cases hit


variable {p : Program} {fs : Signatures} {f : TypedFn} {x : Storage.Machine} {calls : Calls}

theorem replay {fuel : Nat} {state : State} (checked : Checked p fs)
    (safe : Safe fs x.project) (before : Cursor.Matches x.project state)
    (enough : Cursor.clock state ≤ fuel) (done : Terminates (driver p f) x) :
    ∃ ticks, verdict p fuel x = some (ticks,true) := by
  induction done generalizing state fuel with
  | endAt yes =>
    obtain ⟨n,out,rfl⟩ := yes
    exact ⟨n,by cases fuel <;> rfl⟩
  | @next x y go _ ih =>
    rcases go with rfl | hit
    · exact ih safe before enough
    obtain ⟨ran,typed⟩ := move checked safe hit
    obtain ⟨after,framed,advanced⟩ := Cursor.advance before (Storage.advance ran)
    have charged := Cursor.charged advanced
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨ticks,ok⟩ := ih typed framed (fuel := fuel) (by omega)
      cases x with
      | returned => cases hit
      | active => exact ⟨ticks,by simp [verdict,hit,ok]⟩

theorem fixed {vs : List Value} (checked : Checked p fs)
    (safe : Safe fs (Storage.start f vs).project) :
    Terminates (driver p f) (Storage.start f vs) ↔
      ∃ ticks, verdict p Cursor.budget (Storage.start f vs) = some (ticks,true) := by
  constructor
  · intro done
    let state := State.live 0 [] (setup f.locals.length vs) [Cont.block f.body]
    have before : Cursor.Matches (Storage.start f vs).project state := by
      rw [Storage.initial]
      exact .live .base
    exact replay checked safe before (Nat.le_refl _) done
  · rintro ⟨_,hit⟩
    exact completed hit

def agreesAtBudget (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c w n, Admission.Generated c w n → calls c w n (.ok (.returned (.bool true))) →
    ∃ ticks, verdict p Cursor.budget (Storage.start f (params c w n)) = some (ticks,true)

theorem bounded (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    covered p f calls ↔ agreesAtBudget p f calls := by
  constructor
  · intro seen c w n generated yes
    obtain ⟨x,init,done⟩ := seen c w n ⟨generated,yes⟩
    change x = Storage.start f (params c w n) at init
    subst x
    exact (fixed checked (start valid sig generated)).mp done
  · intro seen c w n yes
    exact ⟨_,rfl,(fixed checked (start valid sig yes.1)).mpr (seen c w n yes.1 yes.2)⟩

end NativeProof.Frames.Raw
