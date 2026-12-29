import HostEchoServeProof
import ThreadQuestionFacts

/-! Bind the rules to the real thread projection and its ordered output.
    This checks the generated questions. Thread execution and preservation
    of the lock invariant across callbacks require separate arguments. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoServeRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {rows : List Obligation}

def sequence : List (Nat × Class × WindowRows.Rule) :=
  [(3,.invariantEntry,first), (3,.invariantPreserved,outerPreserved), (3,.termination,outerRank),
   (5,.overflow,bump), (10,.overflow,capacity), (16,.overflow,convert), (17,.overflow,sum),
   (19,.overflow,convert), (22,.invariantEntry,innerStart), (22,.invariantPreserved,innerPreserved),
   (22,.termination,innerRank), (24,.bounds,lower), (24,.bounds,upper),
   (35,.precondition,send), (35,.precondition,report), (37,.overflow,widen), (38,.overflow,advance),
   (44,.precondition,shift), (45,.overflow,remaining), (47,.assertion,lock)]

def layout (ordered : List Obligation) : Bool :=
  ordered.length == sequence.length && (ordered.zip sequence).all fun (g,site,cls,r) =>
    decide (g.site = some site ∧ g.cls = cls ∧ g.claim = r.conclusion) &&
    ThreadQuestions.lockDemand g == (site == 47)

def verify (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun f =>
    f.name.modName == "main" && f.name.name == "serve_connection" &&
    (Goal.goals p f).isNone && (HostQuestions.walk p f none).isNone &&
    (HostQuestions.projected p f).any fun rows =>
      rows.length == 20 && rows.all accepts && layout (rows.mergeSort Obligation.before)

structure Certificate (p : Schema.Program) (f : Func) (rows : List Obligation) : Prop where
  fn : p.fns[7]? = some f
  name : f.name.modName = "main" ∧ f.name.name = "serve_connection"
  absent : Goal.goals p f = none
  ordinary : HostQuestions.walk p f none = none
  projected : HostQuestions.projected p f = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 20
  matched : layout (rows.mergeSort Obligation.before) = true
  all : ∀ (q : Schema.Program) [m : Meaning], @Wrapper.AllGoals m q rows

theorem verified (ok : verify p = true) : ∃ f rows, Certificate p f rows := by
  simp only [verify,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at ok
  obtain ⟨f,fn,⟨⟨name,absent⟩,ordinary⟩,rows,projected,⟨size,accepted⟩,layout⟩ := ok
  exact ⟨f,rows,fn,name,absent,ordinary,projected,
    by simp [HostQuestions.goals,absent,ordinary,projected],size,layout,
    fun _ {_} g mem => valid (List.all_eq_true.mp accepted g mem)⟩

theorem Certificate.orderedValid [Meaning] (ok : Certificate p f rows) :
    Wrapper.AllGoals p (rows.mergeSort Obligation.before) :=
  fun g mem => ok.all p g ((List.mergeSort_perm _ _).mem_iff.mp mem)

theorem Certificate.erased [Meaning] (ok : Certificate p f rows) :
    HostQuestions.walk (ThreadQuestions.payloads p) (ThreadQuestions.erase p f) (some f) = some rows ∧
    Wrapper.AllGoals (ThreadQuestions.payloads p) rows := by
  have h := ok.projected
  simp only [HostQuestions.projected,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟩,_,walk⟩ := h
  exact ⟨walk,ok.all _⟩

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f rows, Certificate p f rows := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
#print axioms Certificate.orderedValid
#print axioms Certificate.erased
end Makoto.S1.HostLive.StaticFlow.EchoServeRows
