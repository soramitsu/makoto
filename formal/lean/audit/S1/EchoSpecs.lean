import DataSpecQuestions
import EchoModel

/-! Definedness and descent for the original decimal declaration.
    Each digit access in valid_port carries its own in-bounds hypothesis.
    These four questions do not depend on either specification function. -/
namespace Makoto.S1.Raw.Full.Goal.EchoSpecs
open Schema SpecQuestions
set_option autoImplicit false
set_option maxHeartbeats 3000000

def index : Term := .var (.free 1 .MathInt)
def size : Term := .len (.var (.free 0 (.Slice (.Int .U8))))
def prior : Term := .bin .sub index (.int 1)
def bounded (x : Term) : Term := ((Term.int 0).le x).and (x.lt size)
def decrease : Term := ((Term.int 0).le index).and (prior.lt index)

def question (q : Question) (cls : Goal.Class) (facts : List Term) (claim : Term) : Bool :=
  !q.refinement && q.obligation.site.isNone && decide (q.obligation.cls = cls) &&
    decide (q.obligation.claim = claim) && facts.all fun h => decide (h ∈ q.obligation.hyps)

def tests : List Term := [(index.le (.int 0)).not,(Term.bin .gt index size).not]

def decimal : List Question → Bool
  | [a,b] => question a .specWf tests (bounded prior) && question b .termination tests decrease
  | _ => false

def port : List Question → Bool
  | [a,b] => question a .specWf [bounded index] (bounded index) &&
      question b .specWf [bounded index] (bounded index)
  | _ => false

def verify (p : Program) : Bool :=
  EchoModel.check p && (SpecQuestions.goals p 0).any decimal && (SpecQuestions.goals p 1).any port

structure Bundle (p : Program) : Prop where
  package : p.package = "echo"
  count : p.specFns.length = 2
  model : ∃ m, Follows p m
  exactModel : ∀ m, Follows p m → EchoModel.Exact m
  each : ∀ i, i < p.specFns.length → ∃ qs, SpecQuestions.goals p i = some qs ∧
    qs.length = 2 ∧ (if i = 0 then decimal qs else port qs) = true ∧
    ∀ [m : Meaning], ∀ q ∈ qs, @Obligation.Valid m p q.obligation

variable {p : Program} {qs : List Question} {q : Question}

private theorem valid [Meaning] {cls : Goal.Class} {facts : List Term} {claim : Term}
    (ok : question q cls facts claim = true)
    (proof : ∀ ρ, (∀ h ∈ facts, h.holds p ρ) → claim.holds p ρ) : q.obligation.Valid p := by
  simp only [question,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro ρ _ terms
  rw [ok.1.2]
  exact proof ρ fun h mem => terms h (ok.2 h mem)

theorem decimalValid [Meaning] (ok : decimal qs = true) :
    qs.length = 2 ∧ ∀ q ∈ qs, q.obligation.Valid p := by
  unfold decimal at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rfl,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · apply valid a
    intro ρ facts
    simp [tests,bounded,prior,numeric] at facts ⊢
    omega
  · apply valid b
    intro ρ facts
    simp [tests,decrease,prior,numeric] at facts ⊢
    omega

theorem portValid [Meaning] (ok : port qs = true) :
    qs.length = 2 ∧ ∀ q ∈ qs, q.obligation.Valid p := by
  unfold port at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rfl,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨valid a (fun _ facts => facts _ (.head _)),valid b (fun _ facts => facts _ (.head _))⟩

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,EchoModel.check,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨pkg,n⟩,table⟩,d⟩,v⟩,xs,made,x⟩,ys,other,y⟩ := ok
  letI := Countdown.model p
  refine ⟨pkg,n,⟨_,Countdown.follows table⟩,?_,?_⟩
  · intro m eqs input bytes
    exact ⟨EchoDecimal.value eqs d input bytes,EchoPort.truth eqs d v input bytes⟩
  · intro i lt
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl
    · exact ⟨xs,made,(decimalValid (p := p) x).1,x,fun {_} => (decimalValid x).2⟩
    · exact ⟨ys,other,(portValid (p := p) y).1,y,fun {_} => (portValid y).2⟩

#print axioms verified
end Makoto.S1.Raw.Full.Goal.EchoSpecs
