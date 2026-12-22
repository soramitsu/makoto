import SemanticsPaths
namespace NiuePay.SemanticsFlow
set_option autoImplicit false

/- No assumption of a regular data path or of a particular decode word.
   Only completed primitive calls are steps. The bound counts jumps
   inside the frame, excluding time in a cleanup implementation. -/

def OnlyCleanup (ops : List Op) : Prop :=
  ∀ a ∈ ops, ∃ g, a = .call g ∧ g.cleanup

def Ends (p : Array Block) (x : Exit) : Nat → Prop
  | 0 => x = .ret
  | fuel+1 =>
    x = .ret ∨ ((∃ j, Transfer true x j) ∧
      ∀ j, Transfer true x j → ∃ c, p[j]? = some c ∧ OnlyCleanup c.ops ∧ Ends p c.exit fuel)

variable {f g : Proc} {p : Array Block} {b : Block} {s : State} {as : List Op}
  {a : Op} {n : Nat}

theorem quarantine (checked : validate f p) (dec : f.decoder) (exc : s.pending)
    (path : Reach f p b as s) :
    OnlyCleanup as ∧ Reach f p b [] s := by
  induction as with
  | nil => exact ⟨by simp [OnlyCleanup],path⟩
  | cons a as ih =>
    have law := allPaths checked path
    cases a <;> simp [Legal,exc,dec] at law
    rename_i c
    have idStep : Effect s (.call c) s := by
      have step := Effect.call (s := s) c false (by simp)
      simpa using step
    obtain ⟨rest,ending⟩ := ih (.next path idStep)
    refine ⟨?_,ending⟩
    intro op h
    rcases List.mem_cons.mp h with eq|mem
    · exact ⟨c,eq,law.2.2.2.1⟩
    · exact rest op mem

theorem progress (checked : validate f p) (path : Reach f p b [] s) (exc : s.pending) :
    b.exit = .ret ∨ ∃ j, Transfer true b.exit j := by
  obtain ⟨u,cov,h⟩ := invariant checked path
  cases e : b.exit with
  | ret => exact Or.inl rfl
  | trap => simp [scan,exits,e,cov.2 exc] at h
  | test yes no => exact Or.inr ⟨yes,.test yes no⟩
  | jump js =>
    cases js with
    | nil => simp [scan,exits,e] at h
    | cons i is => exact Or.inr ⟨i,.jump (by simp)⟩

theorem bounded (checked : validate f p) (normal : f.cleanup = false)
    (dec : f.decoder) (exc : s.pending)
    (path : Reach f p b [] s) (pos : 0 < b.distance) (lt : b.distance ≤ n) :
    Ends p b.exit n := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rcases progress checked path exc with ret|step
    · exact Or.inl ret
    refine Or.inr ⟨step,fun j tr => ?_⟩
    rw [← exc] at tr
    obtain ⟨c,hc,land⟩ := destinations checked path tr
    obtain ⟨only,done⟩ := quarantine checked dec exc (.enter path tr hc)
    have h : 0 < c.distance := of_decide_eq_true (land.1.2 exc)
    have k := land.2 exc normal pos
    exact ⟨c,hc,only,ih done h (by omega)⟩

/-- From any exceptional prefix, all ordinary data alternatives return
    the pending flag within one jump plus the largest distance. -/
theorem delivery (checked : validate f p) (normal : f.cleanup = false)
    (dec : f.decoder) (exc : s.pending) (path : Reach f p b as s)
    (limit : ∀ c ∈ p, c.distance ≤ n) :
    OnlyCleanup as ∧ Ends p b.exit (n+1) := by
  obtain ⟨only,done⟩ := quarantine checked dec exc path
  refine ⟨only,?_⟩
  rcases progress checked done exc with ret|step
  · exact Or.inl ret
  refine Or.inr ⟨step,fun j tr => ?_⟩
  rw [← exc] at tr
  obtain ⟨c,hc,land⟩ := destinations checked done tr
  obtain ⟨clean,last⟩ := quarantine checked dec exc (.enter done tr hc)
  have h : 0 < c.distance := of_decide_eq_true (land.1.2 exc)
  obtain ⟨i,rfl⟩ := Array.getElem?_eq_some_iff.mp hc
  exact ⟨_,Array.getElem?_eq_some_iff.mpr ⟨i,rfl⟩,clean,
    bounded checked normal dec exc last h (limit _ (Array.getElem_mem i))⟩

theorem resetBeforeUse {i : Nat} (checked : validate f p)
    (path : Reach f p b (.use i::as) s) :
    s.pending = false ∧ i < f.cells ∧ s.reset i := allPaths checked path

#print axioms quarantine
#print axioms progress
#print axioms bounded
#print axioms delivery
#print axioms resetBeforeUse
end NiuePay.SemanticsFlow
