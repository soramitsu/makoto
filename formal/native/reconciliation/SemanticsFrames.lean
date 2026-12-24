import SemanticsUnwind
namespace NiuePay.SemanticsFlow
set_option autoImplicit false

/-- The relation links summary records to complete generated bodies.
    A call can use any body with its summary, even two different ones
    on repeated visits. Opaque external leaves preserve the flag.
    The nested return rule itself trusts no summary of the callee. -/
abbrev Bodies := Proc → Array Block → Prop

inductive Prefix (env : Bodies) : Proc → Array Block → Bool →
    Block → List Op → State → Prop where
  | beginAt {f : Proc} {p : Array Block} {initial : Bool} {b : Block} : p[0]? = some b →
      Prefix env f p initial b b.ops ⟨fun _ => False,initial⟩
  | localStep {f : Proc} {p : Array Block} {initial : Bool} {b : Block} {s t : State} {a : Op} {as : List Op} :
      Prefix env f p initial b (a::as) s → (∀ g, a ≠ .call g) →
      Effect s a t → Prefix env f p initial b as t
  | branch {f : Proc} {p : Array Block} {initial : Bool} {b c : Block} {s : State} {j : Nat} :
      Prefix env f p initial b [] s → Transfer s.pending b.exit j → p[j]? = some c →
      Prefix env f p initial c c.ops s
  | external {f : Proc} {p : Array Block} {initial : Bool} {b : Block} {s : State} {as : List Op} {g : Proc} :
      Prefix env f p initial b (.call g::as) s → g.rank = 0 →
      Prefix env f p initial b as s
  | resume {f : Proc} {p : Array Block} {initial : Bool} {b c : Block} {s t : State} {as : List Op} {g : Proc} {q : Array Block} :
      Prefix env f p initial b (.call g::as) s → env g q →
      Prefix env g q s.pending c [] t → c.exit = .ret →
      Prefix env f p initial b as ⟨s.reset,t.pending⟩

variable {env : Bodies} {f : Proc} {p : Array Block} {b : Block}
  {initial : Bool} {as : List Op} {s : State}

def Checked (env : Bodies) := ∀ g q, env g q → validate g q

theorem frames (total : Checked env) (trace : Prefix env f p initial b as s)
    (body : env f p) (start : initial → f.cleanup) :
    Reach f p b as s ∧ (s.pending → initial ∨ f.risk) ∧ (initial → s.pending) := by
  induction trace with
  | beginAt atFirst => exact ⟨.start atFirst start,Or.inl,id⟩
  | branch _ edge hit ih =>
    obtain ⟨path,h⟩ := ih body start
    exact ⟨.enter path edge hit,h⟩
  | @external _ _ _ b u rest g _ _ ih =>
    obtain ⟨path,h⟩ := ih body start
    have pass : Effect u (.call g) u := by
      simpa using Effect.call (s := u) g false (by simp)
    exact ⟨.next path pass,h⟩
  | localStep _ plain action ih =>
    obtain ⟨path,h,k⟩ := ih body start
    have law := allPaths (total _ _ body) path
    refine ⟨.next path action,?_⟩
    cases action with
    | call g => exact (plain g rfl).elim
    | handle =>
      exact ⟨fun t => by contradiction,fun t => by
        have diff := law.2
        simp [start t] at diff⟩
    | raise => exact ⟨fun _ => Or.inr law.2,fun _ => rfl⟩
    | _ => exact ⟨h,k⟩
  | @resume _ _ _ b c u v rest g q _ child _ _ ih sub =>
    obtain ⟨path,h,k⟩ := ih body start
    have law := allPaths (total _ _ body) path
    obtain ⟨_,cause,keep⟩ := sub child law.2.2.2.1
    have real : Effect u (.call g) ⟨u.reset,v.pending⟩ := by
      cases flag : u.pending with
      | false =>
        have can : v.pending → g.risk := fun x =>
          (cause x).resolve_left (by simp [flag])
        simpa [flag] using Effect.call (s := u) g v.pending can
      | true =>
        simpa [flag,keep flag] using Effect.call (s := u) g false (by simp)
    exact ⟨.next path real,fun exc => (cause exc).elim h (fun x => Or.inr (law.2.1 x)),
      fun i => keep (k i)⟩

theorem exceptionalPrefix {n : Nat}
    (total : Checked env) (body : env f p) (trace : Prefix env f p false b as s)
    (ordinary : f.cleanup = false) (decoder : f.decoder) (pending : s.pending)
    (bound : ∀ c ∈ p, c.distance ≤ n) :
    OnlyCleanup as ∧ Ends p b.exit (n+1) :=
  delivery (total _ _ body) ordinary decoder pending
    (frames total trace body (by simp)).1 bound

theorem nestedRead {i : Nat} (total : Checked env) (body : env f p)
    (trace : Prefix env f p false b (.use i::as) s) :
    s.pending = false ∧ i < f.cells ∧ s.reset i :=
  resetBeforeUse (total _ _ body) (frames total trace body (by simp)).1

#print axioms frames
#print axioms exceptionalPrefix
#print axioms nestedRead
end NiuePay.SemanticsFlow
