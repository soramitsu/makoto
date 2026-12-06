import audit.NativeProof.TranslateRoots
import audit.NativeProof.ScalarConstruction

namespace NativeProof.TranslateRoots
open ScalarConstruction ScalarNodes ScalarDag

/-- Ordered construction events in a single shared graph. They can include
extra gates created before an unsupported hypothesis returned an error. -/
inductive Built (xs : List Int) : Graph Row → List (Nat × Formula) → Graph Row → Prop
  | nil : Built xs g [] g
  | cons (one : Build (fun r => decide (0 ≤ value r xs)) (tree f) g mid i)
      (rest : Built xs mid ts out) : Built xs g ((i,f)::ts) out

theorem shared_ids (xs : List Int) (events : Built xs g ts out) (m : Nat → Bool)
    (initial : Good (fun r => decide (0 ≤ value r xs)) m g) :
    ∃ final, Good (fun r => decide (0 ≤ value r xs)) final out ∧
      Extends m final g.length out.length ∧
      ∀ t ∈ ts, final t.1 = t.2.truth xs := by
  induction events generalizing m with
  | nil => exact ⟨m,initial,⟨Nat.le_refl _, fun _ _ => rfl⟩,by simp⟩
  | cons one _ ih =>
    obtain ⟨mid,h₁,e₁,inRange,root⟩ := constructed one initial
    obtain ⟨final,h₂,e₂,tail⟩ := ih mid h₁
    refine ⟨final,h₂,⟨Nat.le_trans e₁.size e₂.size,?_⟩,?_⟩
    · intro j hj
      exact (e₂.old j (Nat.lt_of_lt_of_le hj e₁.size)).trans (e₁.old j hj)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | prior
      · rw [e₂.old _ inRange,root,tree_correct]
      · exact tail t prior

/-- On the supported scalar expression language, successful term(...).prop()
already supplies the source truth value needed by this assembly. -/
theorem scalar_truth (xs : List Int) (env : Nat → Option DVal) (rho : Nat → Option SVal)
    (e : Expr) (f : Formula) (agree : ∀ j v, env j = some v → rho j = some (denote xs v))
    (compiled : compile xs.length env e = some (.prop f)) :
    f.truth xs = true ↔ evaluate rho e = some (.prop true) := by
  rw [expression _ _ _ _ agree compiled]
  simp [denote]

/-- Positive list equality can be weakened to equality of its two lengths.
The upper-level implication retains the original equality as a premise. -/
theorem positive_list_equality (a b : List α) (h : a = b) :
    decide ((a.length : Int) = (b.length : Int)) = true := by simp [h]

/-- Start from the empty graph. Derive a single gate valuation for all
retained IDs, the claim and length facts, and the full schedule from its
graph matches. No single-root interpretations are assumed mutually compatible. -/
theorem graph_claim (storage : Row) (n : Nat) (keep : Nat → Bool) (cols : List Nat)
    (rows : Branches) (plan : Prefix.Plan Nat) (events : List (Nat × Formula))
    (graph : Graph Row) (built : Built ((List.range' 1 n).map storage) [] events graph)
    (matched : matchesGraph graph plan) (claimId : Nat) (p : Prop) (hs : List Hyp)
    (ls : List (Nat × Nat))
    (claim : ∃ f, (claimId,f) ∈ events ∧ (f.truth ((List.range' 1 n).map storage) = true ↔ p))
    (hyps : ∀ h ∈ hs, ∀ i, h.2 = .accepted i →
      ∃ f, (i,f) ∈ events ∧ (h.1 → f.truth ((List.range' 1 n).map storage) = true))
    (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, ∃ f, (l.1,f) ∈ events ∧
      f.truth ((List.range' 1 n).map storage) = decide (0 ≤ (l.2 : Int)))
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ rs raw, assemble (.accepted claimId) hs ls = some rs →
      Prefix.expansion rs plan = some raw →
      ∀ b ∈ raw, ∀ r ∈ b, ∀ j ∈ List.range' 1 n, keep j = false → r j = 0)
    (done : translate (.accepted claimId) hs ls plan cols = some rows)
    (checked : Refutes (cols.map storage) rows) : p := by
  let xs := (List.range' 1 n).map storage
  obtain ⟨m,valid,_,ids⟩ := shared_ids xs built (fun _ => false)
    ⟨by simp [ScalarNodes.valid],by simp,by simp⟩
  apply translated_claim m p _ hs ls plan storage n keep cols rows _ _ hold _
    (plan_agrees xs graph m valid.values plan matched) order zeros done checked
  · obtain ⟨f,mem,eq⟩ := claim
    change (m claimId = true ↔ p)
    rw [show m claimId = f.truth xs from ids _ mem]
    exact eq
  · intro h member
    obtain ⟨prop,status⟩ := h
    cases status with
    | accepted i =>
      obtain ⟨f,mem,eq⟩ := hyps (prop,.accepted i) member i rfl
      change prop → m i = true
      rw [show m i = f.truth xs from ids _ mem]
      exact eq
    | unsupported | failed => trivial
  · intro l member
    obtain ⟨f,mem,eq⟩ := lengths l member
    exact (ids _ mem).trans eq

end NativeProof.TranslateRoots
