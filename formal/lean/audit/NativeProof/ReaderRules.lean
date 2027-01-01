import audit.NativeProof.WriterMachine

/-! Rules for what a finished run of the lifted functions says about its
result. A run that stops satisfies every statement. -/
namespace NativeProof.ReaderRules
open WriterMachine

def Gives (x : Option α) (post : α → Prop) : Prop := ∀ a, x = some a → post a

theorem Gives.some {a : α} {post : α → Prop} (h : post a) : Gives (some a) post := by
  rintro _ ⟨⟩; exact h
theorem Gives.bind {x : Option α} {k : α → Option β} {mid : α → Prop} {post : β → Prop} (a : Gives x mid)
    (b : ∀ v, mid v → Gives (k v) post) : Gives (x.bind k) post := by
  intro r run
  obtain ⟨v,first,rest⟩ := Option.bind_eq_some_iff.mp run
  exact b v (a v first) r rest
/-- A step whose result does not matter. -/
theorem Gives.skip {x : Option α} {k : α → Option β} {post : β → Prop} (b : ∀ v, x = Option.some v → Gives (k v) post) :
    Gives (x.bind k) post := Gives.bind (mid := fun v => x = Option.some v) (fun _ h => h) b
theorem Gives.ite {c : Bool} {a b : Option α} {post : α → Prop} (yes : c = true → Gives a post) (no : c = false → Gives b post) :
    Gives (if c then a else b) post := by
  cases c with
  | true => simpa using yes rfl
  | false => simpa using no rfl
theorem Gives.mono {x : Option α} {p q : α → Prop} (a : Gives x p) (h : ∀ v, p v → q v) : Gives x q := fun v e => h v (a v e)

/-- What holds after a round of a loop that can leave its function. -/
def Turn (inv : σ → Prop) (post : ρ → Prop) : Flow σ ρ → Prop
  | .more s => inv s
  | .done r => post r

theorem Gives.each {n : Nat} {body : Nat → σ → Option σ} {s : σ} (inv : Nat → σ → Prop) (start : inv 0 s)
    (step : ∀ i s, i < n → inv i s → Gives (body i s) (inv (i+1))) : Gives (each n body s) (inv n) := by
  have go : ∀ k i s, i + k = n → inv i s → Gives (eachFrom body k i s) (inv n) := by
    intro k
    induction k with
    | zero => intro i s e h; exact Gives.some (by simpa [← e] using h)
    | succ k ih => intro i s e h; exact Gives.bind (step i s (by omega) h) fun t good => ih (i+1) t (by omega) good
  exact go n 0 s (by omega) start

theorem Gives.scan {n : Nat} {body : Nat → σ → Option (Flow σ ρ)} {s : σ} {post : ρ → Prop} (inv : Nat → σ → Prop)
    (start : inv 0 s) (step : ∀ i s, i < n → inv i s → Gives (body i s) (Turn (inv (i+1)) post)) :
    Gives (scan n body s) (Turn (inv n) post) := by
  have go : ∀ k i s, i + k = n → inv i s → Gives (scanFrom body k i s) (Turn (inv n) post) := by
    intro k
    induction k with
    | zero => intro i s e h; exact Gives.some (by simpa [Turn,← e] using h)
    | succ k ih =>
      intro i s e h
      refine Gives.bind (step i s (by omega) h) fun t good => ?_
      cases t with
      | more t => exact ih (i+1) t (by omega) good
      | done r => exact Gives.some good
  exact go n 0 s (by omega) start

theorem Gives.spin {cond : σ → Option Bool} {body : σ → Option (Flow σ ρ)} {post : ρ → Prop} (inv : σ → Prop) (last : σ → Prop)
    (stop : ∀ s, inv s → cond s = Option.some false → last s)
    (step : ∀ s, inv s → cond s = Option.some true → Gives (body s) (Turn inv post)) :
    ∀ f s, inv s → Gives (spin cond body f s) (Turn last post) := by
  intro f
  induction f with
  | zero => intro s _ r run; cases run
  | succ f ih =>
    intro s h
    refine Gives.skip fun c eq => ?_
    refine Gives.ite (fun yes => ?_) fun no => ?_
    · subst yes
      refine Gives.bind (step s h eq) fun t good => ?_
      cases t with
      | more t => exact ih t good
      | done r => exact Gives.some good
    · subst no; exact Gives.some (stop s h eq)

theorem Gives.after {x : Option (Flow σ ρ)} {leave : ρ → Option τ} {next : σ → Option τ} {inv : σ → Prop} {out : ρ → Prop} {post : τ → Prop}
    (a : Gives x (Turn inv out)) (b : ∀ s, inv s → Gives (next s) post) (c : ∀ r, out r → Gives (leave r) post) :
    Gives (after leave x next) post := by
  refine Gives.bind a fun t good => ?_
  cases t with
  | more t => exact b t good
  | done r => exact c r good

end NativeProof.ReaderRules
