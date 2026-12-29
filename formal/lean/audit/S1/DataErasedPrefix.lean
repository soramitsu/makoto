import DataErasedControl

/-! The symbolic state after a verified sequence of ghost instructions
    describes the very same runtime store. Ordinary proof instructions
    use their existing soundness theorem, including version changes. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f : Func} {entry : List (Option Term)}
    {site fuel n c N : Nat} {k : GhostKind} {span : Span} {s : Store}
    {Q : Store → Value → Prop} {L : Logic p f Q} {ini : Nat → Image}
    {σ : Sym} {o : Out} {ρ : Valuation} {ℓ : Nat → Nat} {total : Bool}
    {vers : List Nat} {proofs code : Block}

theorem learn
    (ok : statement p f entry fuel ⟨.Ghost k,site,span⟩ c vers σ = some o)
    (sound : Sound p total o.goals) (le : N ≤ c)
    (h : Models p f ℓ N ρ σ s) :
    o.exits = [] ∧ ∃ τ, o.next = some τ ∧ Models p f ℓ N ρ τ s := by
  obtain ⟨v,agree,h⟩ := h
  have extra (a : action p f entry fuel site k c vers σ = some o) :
      o.exits = [] ∧ ∃ τ, o.next = some τ ∧ Models p f ℓ N ρ τ s := by
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at a
    obtain ⟨_,_,added,seen,rfl⟩ := a
    exact ⟨rfl,_,rfl,v,agree,add h (checked (valid p f entry fuel) seen sound h)⟩
  have old (a : Goal.stmt p f entry ⟨.Ghost k,site,span⟩ c vers σ = some o) :
      o.exits = [] ∧ ∃ τ, o.next = some τ ∧ Models p f ℓ N ρ τ s := by
    obtain ⟨low,ok⟩ := ofStmt a
    have simple : Goal.simple p f entry site c vers σ (.Ghost k) = some o := ok
    obtain ⟨_,exits,_,τ,v',next,more,now⟩ :=
      (simples (span := span) simple sound low h).2 {data := s} rfl h.shape
    exact ⟨exits,τ,next,v',agree.trans (more.less le),now⟩
  cases k <;> first | exact extra ok | exact old ok | exact Snapshot.learn ok le ⟨v,agree,h⟩

/-- The actual generator still processes every erased site. The runtime
    cursor in this rule starts immediately after those sites. -/
theorem reduced (only : proofs.all ghost = true)
    (tail : Runs L entry ini code (block p f entry fuel code)) :
    Runs L entry ini code (block p f entry fuel (proofs ++ code)) := by
  induction proofs with
  | nil => exact tail
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at only
    obtain ⟨kind,site,span⟩ := x
    have eq : ∃ k, kind = .Ghost k := by
      have here := only.1
      cases kind <;> first | exact ⟨_,rfl⟩ | contradiction
    obtain ⟨k,rfl⟩ := eq
    intro c vers σ o N ρ ℓ ok sound base w pos n s spine h lands
    simp only [List.cons_append,block,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,one,ok⟩ := ok
    cases eq : a.next with
    | none =>
      rw [eq] at ok
      simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,rfl⟩ := ok
      obtain ⟨_,_,next,_⟩ := learn one sound base.le h
      rw [eq] at next
      contradiction
    | some τ =>
      rw [eq] at ok
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨b,more,rfl⟩ := ok
      obtain ⟨_,_,next,h'⟩ := learn one sound.left base.le h
      rw [eq] at next
      cases next
      exact ih only.2 _ _ _ b N ρ more sound.right
        ⟨by have := base.le; omega,base.past⟩ w pos n s spine h' fun m le =>
        ⟨(lands m le).next,fun x mem => (lands m le).exits x (List.mem_append_right _ mem)⟩

#print axioms learn
#print axioms reduced
end Makoto.S1.Raw.Full.Goal.Erased
