import HostDeclared
import DataExampleTranscript

/-! The extended transcript keeps every plan question. It also carries
    refinement and definedness obligations outside the signed conclusion.
    Those obligations prevent an ordinary plan from existing. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

def TranscriptVerified [Meaning] (p : Schema.Program) : Prop :=
  ∀ e ∈ p.examples, ∃ ds q, prepare p e = some (ds,q) ∧ ∀ ρ : Valuation,
    (∀ d ∈ ds, d.2.holds p ρ) ∧ (∀ t ∈ q.wellFormed, t.holds p ρ) ∧
    (∀ t ∈ q.requires, t.holds p ρ) ∧ ((∀ t ∈ q.ensures, t.holds p ρ) ↔ e.positive = true)

variable {p : Schema.Program}

theorem sameQuestions [Meaning] (ok : Scalar.Verified p) : TranscriptVerified p := by
  intro e mem
  obtain ⟨q,h,valid⟩ := ok e mem
  exact ⟨[],q,by simp [prepare,h],fun ρ => ⟨by simp,valid ρ⟩⟩

private theorem simpleTags {gs : List (List (Kind × Term))} {es : List Schema.Example}
    (generated : es.mapM (transcript p) = some gs)
    (made : ∀ e ∈ es, ∃ q, plan p e = some q) :
    ∀ row ∈ gs, ∀ r ∈ row, r.1 = Kind.example := by
  induction es generalizing gs with
  | nil =>
    simp at generated
    simp [generated]
  | cons e es ih =>
    obtain ⟨q,plan⟩ := made e (by simp)
    have first := unchanged (p := p) (e := e) (qs := q.questions) (by simp [questions,plan])
    simp only [List.mapM_cons,first,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at generated
    obtain ⟨rest,ok,rfl⟩ := generated
    intro row mem r inside
    rcases List.mem_cons.mp mem with rfl|other
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
      rfl
    · exact ih ok (fun x hx => made x (List.mem_cons_of_mem _ hx)) row other r inside

theorem onlyExampleTags [Meaning] {gs : List (List (Kind × Term))}
    (ok : Scalar.Verified p) (generated : p.examples.mapM (transcript p) = some gs) :
    ∀ tags ∈ gs.map (List.map Prod.fst), ∀ tag ∈ tags, tag = Kind.example := by
  intro tags member tag inside
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨r,found,rfl⟩ := List.mem_map.mp inside
  apply simpleTags generated _ row mem r found
  intro e present
  obtain ⟨q,made,_⟩ := ok e present
  exact ⟨q,made⟩

end Makoto.S1.Raw.Full.Goal.ExampleGoals

namespace Makoto.S1.HostReserve.VC.Package
open Raw.Full.Goal
set_option autoImplicit false

def TranscriptDeclarations [Meaning] (p : Schema.Program) : Prop :=
  (∀ i, i < p.specFns.length → ∃ qs, SpecQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.obligation.Valid p) ∧
  (∀ i, i < p.lemmas.length → ∃ qs, LemmaQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.Valid p) ∧
  ExampleGoals.TranscriptVerified p

theorem Declarations.transcript [Meaning] {p : Schema.Program} (ok : Declarations p) :
    TranscriptDeclarations p := ⟨ok.1,ok.2.1,ExampleGoals.sameQuestions ok.2.2⟩

end Makoto.S1.HostReserve.VC.Package
