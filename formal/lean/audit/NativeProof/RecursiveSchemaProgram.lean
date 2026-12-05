import audit.NativeProof.RecursiveSchemaDecl

/-! Composition. Validation rejects call cycles through more than one
declaration, so the declarations can be listed newest first with every body
mentioning only itself and older declarations. `Layered` asks more than that
ordering: every body's value must be unchanged under external tables that
agree on the older names at their arities, and older names must be fresh.
Deriving that from the validated dependency graph is open. If the program is
layered, every recursive declaration is admitted and every other body ignores
its own name, then for one evaluator family and ambient environment the
program has a table of solutions, solutions agree at declared arities, and a
solution restricted to an older suffix is that suffix's solution. -/
namespace NativeProof.RecursiveSchemas
open Descent

variable {V : Type}

structure Decl where
  name : Name
  pids : List Nat
  body : Term
  /-- The `decreases` measure of a recursive declaration. -/
  measure : Option Measure

def Sem.withCallee (S : Sem V) (T : Name → List V → V) : Sem V := {S with callee := T}

/-- Evaluators indexed by the declaration being defined and the meanings of
the other declarations. -/
abbrev Evals (V : Type) := Name → (Name → List V → V) → Eval V

def AgreeOn (ds : List Decl) (T T' : Name → List V → V) : Prop :=
  ∀ d ∈ ds, ∀ a : List V, a.length = d.pids.length → T d.name a = T' d.name a

/-- What each declaration contributes: an admitted recursive body with lawful,
local evaluators, or a body that does not consult its own name. -/
def DeclOk [Inhabited V] (S : Sem V) (E : Evals V) (d : Decl) : Prop :=
  match d.measure with
  | some m => Admitted d.name m d.pids d.body ∧
      ∀ T, Laws (S.withCallee T) d.name (E d.name T) ∧ Local (S.withCallee T) d.name (E d.name T)
  | none => ∀ T go go' ρ, E d.name T go ρ d.body = E d.name T go' ρ d.body

/-- Newest first: each body depends only on the meanings of older declarations. -/
inductive Layered [Inhabited V] (S : Sem V) (E : Evals V) : List Decl → Prop
  | nil : Layered S E []
  | cons {d : Decl} {rest : List Decl} : Layered S E rest → d.name ∉ rest.map Decl.name →
      (∀ T T' go ρ, AgreeOn rest T T' → E d.name T go ρ d.body = E d.name T' go ρ d.body) →
      DeclOk S E d → Layered S E (d :: rest)

def Solves (E : Evals V) (ρ0 : Nat → V) (ds : List Decl) (T : Name → List V → V) : Prop :=
  ∀ d ∈ ds, ∀ a : List V, a.length = d.pids.length →
    T d.name a = E d.name T (T d.name) (bindAll ρ0 d.pids a) d.body

variable [Inhabited V]

theorem Layered.depends {S : Sem V} {E : Evals V} : ∀ {ds : List Decl}, Layered S E ds →
    ∀ d ∈ ds, ∀ T T' go ρ, AgreeOn ds T T' → E d.name T go ρ d.body = E d.name T' go ρ d.body
  | [], _, d, hd, _, _, _, _, _ => by cases hd
  | _ :: rest, .cons layered _ older _, d, hd, T, T', go, ρ, agree => by
    have tail : AgreeOn rest T T' := fun d' h => agree d' (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hd with rfl | h
    · exact older T T' go ρ tail
    · exact Layered.depends layered d h T T' go ρ tail

omit [Inhabited V] in
theorem update_agree (rest : List Decl) {n : Name} (fresh : n ∉ rest.map Decl.name)
    (T : Name → List V → V) (g : List V → V) :
    AgreeOn rest (fun x => if x = n then g else T x) T := by
  intro d hd a _
  have : d.name ≠ n := fun e => fresh (e ▸ List.mem_map_of_mem hd)
  simp [this]

/-- **Composition.** For the given evaluators and ambient environment, a
layered program has a table of solutions, and any two agree on argument lists
of the declared arities. -/
theorem program_unique (S : Sem V) (E : Evals V) (ρ0 : Nat → V) : ∀ (ds : List Decl), Layered S E ds →
    (∃ T, Solves E ρ0 ds T) ∧ (∀ T T', Solves E ρ0 ds T → Solves E ρ0 ds T' → AgreeOn ds T T')
  | [], _ => ⟨⟨fun _ _ => default, fun _ h => by cases h⟩, fun _ _ _ _ _ h => by cases h⟩
  | d :: rest, .cons layered fresh older ok => by
    obtain ⟨⟨T0, solves0⟩, uniq0⟩ := program_unique S E ρ0 rest layered
    -- The meaning of the newest declaration over the older table.
    have own : ∃ g : List V → V,
        (∀ a, a.length = d.pids.length → g a = E d.name T0 g (bindAll ρ0 d.pids a) d.body) ∧
        ∀ g' : List V → V, (∀ a, a.length = d.pids.length → g' a = E d.name T0 g' (bindAll ρ0 d.pids a) d.body) →
          ∀ a, a.length = d.pids.length → g' a = g a := by
      unfold DeclOk at ok
      split at ok
      next m _ =>
        obtain ⟨adm, lawful⟩ := ok
        obtain ⟨L, loc⟩ := lawful T0
        obtain ⟨⟨g, eqn⟩, uniq⟩ := admitted_unique (S.withCallee T0) L loc adm ρ0
        exact ⟨g, eqn, fun g' h' a ha => uniq g' g h' eqn a ha⟩
      next =>
        refine ⟨fun a => E d.name T0 (fun _ => default) (bindAll ρ0 d.pids a) d.body, fun a _ => ok T0 _ _ _, ?_⟩
        intro g' h' a ha
        rw [h' a ha]
        exact ok T0 _ _ _
    obtain ⟨g, eqn, uniqg⟩ := own
    constructor
    · let T : Name → List V → V := fun x => if x = d.name then g else T0 x
      have agree : AgreeOn rest T T0 := update_agree rest fresh T0 g
      refine ⟨T, ?_⟩
      intro d' hd' a ha
      rcases List.mem_cons.mp hd' with rfl | h
      · have self : T d'.name = g := by simp [T]
        rw [self, eqn a ha]
        exact older T0 T g _ (fun x hx b hb => (agree x hx b hb).symm)
      · have ne : d'.name ≠ d.name := fun e => fresh (e ▸ List.mem_map_of_mem h)
        have same : T d'.name = T0 d'.name := by simp [T, ne]
        rw [same, solves0 d' h a ha]
        exact layered.depends d' h T0 T _ _ (fun x hx b hb => (agree x hx b hb).symm)
    · intro T1 T2 h1 h2
      have tail1 : Solves E ρ0 rest T1 := fun d' h => h1 d' (List.mem_cons_of_mem _ h)
      have tail2 : Solves E ρ0 rest T2 := fun d' h => h2 d' (List.mem_cons_of_mem _ h)
      have agree1 : AgreeOn rest T1 T0 := uniq0 T1 T0 tail1 solves0
      have agree2 : AgreeOn rest T2 T0 := uniq0 T2 T0 tail2 solves0
      have over : ∀ T', AgreeOn rest T' T0 → Solves E ρ0 (d :: rest) T' →
          ∀ a, a.length = d.pids.length → T' d.name a = g a := by
        intro T' agree' sol a ha
        apply uniqg (T' d.name) _ a ha
        intro b hb
        rw [sol d (by simp) b hb]
        exact older T' T0 _ _ agree'
      intro d' hd' a ha
      rcases List.mem_cons.mp hd' with rfl | h
      · rw [over T1 agree1 h1 a ha, over T2 agree2 h2 a ha]
      · rw [agree1 d' h a ha, agree2 d' h a ha]

theorem Layered.suffix {S : Sem V} {E : Evals V} : ∀ (pre : List Decl) {rest : List Decl},
    Layered S E (pre ++ rest) → Layered S E rest
  | [], _, h => h
  | _ :: pre, _, .cons layered _ _ _ => Layered.suffix pre layered

/-- **Callees keep their meaning.** In a layered program, a solution of the
whole program agrees at declared arities with any solution of an older suffix,
for the same evaluators and ambient environment, whether the declaration is
recursive or not. -/
theorem callee_meaning (S : Sem V) (E : Evals V) (ρ0 : Nat → V) (pre rest : List Decl)
    (layered : Layered S E (pre ++ rest)) (T T' : Name → List V → V)
    (whole : Solves E ρ0 (pre ++ rest) T) (alone : Solves E ρ0 rest T') : AgreeOn rest T T' :=
  (program_unique S E ρ0 rest (layered.suffix pre)).2 T T'
    (fun d h => whole d (List.mem_append_right _ h)) alone

end NativeProof.RecursiveSchemas
