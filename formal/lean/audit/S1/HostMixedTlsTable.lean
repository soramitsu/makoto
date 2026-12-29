import HostMixedTlsRows

/-! One ordered table for the five TLS bodies and all ten examples.
    Compare whole obligations, including binders, claims and hypotheses.
    An input table is useful for comparison only. The decoded program
    supplies every proposition and the release proof supplies its validity. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Tls
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

abbrev Examples := List (List (ExampleGoals.Kind × Term))
abbrev Packet := Rows × Examples

def generate (p : Schema.Program) : Option Packet := do
  let rows ← (counts.map Prod.fst).mapM (one p)
  let examples ← p.examples.mapM (ExampleGoals.transcript p)
  return (rows,examples)

structure Uniform (p : Schema.Program) (packet : Packet) : Prop where
  generated : generate p = some packet
  order : labels packet.1 = counts
  functions : (packet.1.map Prod.snd).flatten.length = 99
  each : ∀ i gs, (i,gs) ∈ packet.1 → Item p i gs
  exactBodies : ∀ i f, p.fns[i]? = some f → (f.body.isSome = true ↔
    ∃ gs, (i,gs) ∈ packet.1 ∧ HostQuestions.goals p f = some gs)
  noSpecs : p.specFns = []
  noLemmas : p.lemmas = []
  examples : p.examples.mapM (ExampleGoals.transcript p) = some packet.2
  groups : packet.2.length = 10
  terms : packet.2.flatten.length = 20
  valid : ∀ (m : Meaning) (ρ : Valuation) r, r ∈ packet.2.flatten → @Term.holds m p r.2 ρ

variable {p : Schema.Program} {bs : List UInt8} {xs : Rows} {packet : Packet}

theorem total (shape : labels xs = counts) : (xs.map Prod.snd).flatten.length = 99 := by
  have length (ys : Rows) :
      (ys.map Prod.snd).flatten.length = ((labels ys).map Prod.snd).sum := by
    induction ys with
    | nil => rfl
    | cons row ys ih =>
      obtain ⟨i,gs⟩ := row
      simp only [labels,List.map_cons,List.flatten_cons,List.length_append,List.sum_cons] at ih ⊢
      rw [ih]
  rw [length,shape]
  decide

theorem uniform (base : Meaning) (bundle : TlsCalls.Release p) :
    ∃ result, Uniform p result := by
  obtain ⟨rows,made,shape,items⟩ := assemble
    (ks := counts) (p := p) (fun _ _ member => included base bundle member)
  have ex := bundle.examples
  refine ⟨(rows,TlsExamples.items.map (TlsExamples.emitted p)),?_,shape,total shape,items,fun _ _ slot =>
    complete bundle.cover shape items slot,ex.noSpecs,ex.noLemmas,ex.ordered,?_,ex.count,?_⟩
  · simp only [generate,made,ex.ordered,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · simp only [List.length_map]
    decide
  exact fun m => @ex.trueRows m

theorem Uniform.questions (h : Uniform p packet) (m : Meaning) :
    (packet.1.map Prod.snd).flatten.length + packet.2.flatten.length = 119 ∧
    (∀ g ∈ (packet.1.map Prod.snd).flatten, @Obligation.Valid m p g) ∧
    ∀ ρ r, r ∈ packet.2.flatten → @Term.holds m p r.2 ρ := by
  refine ⟨by rw [h.functions,h.terms],?_,h.valid m⟩
  intro g mem
  obtain ⟨gs,inside,hit⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨i,qs⟩,present,eq⟩ := List.mem_map.mp inside
  change qs = gs at eq
  subst qs
  exact (h.each i gs present).valid m g hit

theorem released (ok : release bs (.ordinary .tls) = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ result, Uniform p result) ∧
    ∀ drivers, Certified bs p drivers := by
  have pass := (Coverage.accepted (r := .tls) ok).1
  obtain ⟨read,checks,_⟩ := WindowsContracts.decoded pass
  obtain ⟨q,unique,bundle,_⟩ := TlsWhole.certified checks
  cases (unique p).mp (Raw.represents read)
  obtain ⟨m,_⟩ := WindowsContracts.modeled pass
  exact ⟨unique,uniform m bundle,fun drivers => (windows (r := .tls) ok drivers).2⟩

private def equalRow (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

def same (x y : Packet) : Bool :=
  letI : DecidableEq Obligation := equalRow
  decide (x = y)

theorem exact {x y : Packet} : same x y = true ↔ x = y := by
  letI : DecidableEq Obligation := equalRow
  exact decide_eq_true_iff

def check (bs : List UInt8) (candidate : Packet) : Option Schema.Program := do
  let p ← release bs (.ordinary .tls)
  let result ← generate p
  guard (same result candidate)
  return p

theorem accepted : check bs packet = some p ↔
    release bs (.ordinary .tls) = some p ∧ Uniform p packet := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,exact]
  constructor
  · rintro ⟨_,ok,_,made,_,rfl,rfl⟩
    obtain ⟨result,h⟩ := (released ok).2.1
    cases Option.some.inj (made.symm.trans h.generated)
    exact ⟨ok,h⟩
  · rintro ⟨ok,h⟩
    exact ⟨p,ok,packet,h.generated,(),rfl,rfl⟩

#print axioms total
#print axioms uniform
#print axioms Uniform.questions
#print axioms released
#print axioms exact
#print axioms accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Tls
