import PairQuestionFacts
import HostWindowRows

/-! Validate the arithmetic and the two ordered writes in the counter
    questions. On the first write the old sent count still constrains
    the new received count. The second write uses the clamped result. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoStats
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def layout : StatsRefinement.Layout := ⟨1,.U64⟩
def pair (i : Nat) : Term := .var (.free i (.Struct 1))
def word (i : Nat) : Term := .var (.free i (.Int .U64))
def flag (i : Nat) : Term := .var (.free i .Bool)
def top : Int := 18446744073709551615

def invariant (v : Term) := StatsRefinement.invariant layout v
def ordered (v : Term) := StatsRefinement.condition layout v

def test (a b : Term) : Term := .test false (a.le b)
def guarded (b : Term) (yes no : Term) : List Term :=
  [(b.eq .yes).imp yes,(b.eq .no).imp no]

def conditional (b : Term) (a c target : Term) : List Term :=
  guarded b (target.eq a) (target.eq c)

def room (x : Term) : Term := .bin .sub (.int top) x
def sum (x y : Term) : Term := .bin .add x y

def fitsSub (d : Term) : Rule := ⟨[d.range .U64],(room d).range .U64⟩

def branch (x d : Term) (i : Nat) : List Term :=
  [(word i).eq x,(word (i+1)).eq (room d),(flag (i+2)).eq (test (word i) (word (i+1)))]

def fitsAdd (x d : Term) (i : Nat) : Rule :=
  ⟨branch x d i ++ [(flag (i+2)).eq .yes,(word (i+3)).eq x,
    (word (i+3)).range .U64,d.range .U64], (sum (word (i+3)) d).range .U64⟩

def saturate (x d : Term) (i : Nat) : List Term :=
  let b := flag (i+2)
  branch x d i ++ [(b.eq .yes).imp ((word (i+3)).eq x)] ++
    guarded b ((word (i+4)).eq (sum (word (i+3)) d)) ((word (i+5)).eq (.int top)) ++
    conditional b (word (i+4)) (word (i+5)) (word (i+6)) ++
    [(word (i+7)).eq (word (i+6))]

def clamp (x y : Term) (i : Nat) : List Term :=
  let b := flag i
  [b.eq (test x y)] ++ guarded b ((word (i+1)).eq x) ((word (i+2)).eq y) ++
    conditional b (word (i+1)) (word (i+2)) (word (i+3)) ++
    [(word (i+4)).eq (word (i+3))]

variable {p : Schema.Program} [Meaning] {ρ : Valuation}
  {x y d : Term} {i : Nat}

omit [Meaning] in
theorem subValid (d : Term) : WindowRows.Valid (fitsSub d) := by
  intro p m ρ all
  simp [fitsSub,room,Term.range,numeric,low,high,Data.signed,Data.bits,top] at all ⊢
  omega

omit [Meaning] in
theorem addValid (x d : Term) (i : Nat) : WindowRows.Valid (fitsAdd x d i) := by
  intro p m ρ all
  simp only [fitsAdd,branch,List.cons_append,List.nil_append,List.forall_mem_cons,
    Term.eq,Term.holdsEq,test,Term.valTest,Term.le,Term.holdsLe,Term.range,Term.and,
    Term.holdsAnd,room,sum,Term.valBin,Term.valInt,Image.numInt,numeric] at all ⊢
  obtain ⟨left,right,check,yes,same,bounds,extra,_⟩ := all
  have ok := judgedYes.mp (check.symm.trans yes)
  rw [left,right,Image.numInt] at ok
  rw [same] at bounds ⊢
  change 0 ≤ _ ∧ _ ≤ top at bounds extra ⊢
  omega

theorem saturated (ok : ∀ h ∈ saturate x d i, h.holds p ρ) :
    (word (i+7)).val p ρ = .int (min ((x.val p ρ).num + (d.val p ρ).num) top) := by
  simp only [saturate,branch,conditional,guarded,List.cons_append,List.nil_append,
    List.forall_mem_cons,Term.eq,Term.holdsEq,Term.imp,Term.holdsImp,test,
    Term.valTest,Term.le,Term.holdsLe,room,sum,Term.valBin,Term.valInt,Image.numInt,numeric] at ok
  obtain ⟨left,right,check,used,add,full,yes,no,out,_⟩ := ok
  rw [left,right,Image.numInt] at check
  rw [out]
  by_cases b : (x.val p ρ).num ≤ top - (d.val p ρ).num
  · have taken : (flag (i+2)).val p ρ = Term.yes.val p ρ := by simp [check,judged,b]
    rw [yes taken,add taken,used taken,Int.min_eq_left (by omega)]
  · have taken : (flag (i+2)).val p ρ = Term.no.val p ρ := by simp [check,judged,b]
    rw [no taken,full taken,Int.min_eq_right (by omega)]

theorem clamped (ok : ∀ h ∈ clamp x y i, h.holds p ρ) :
    (word (i+4)).val p ρ =
      if (x.val p ρ).num ≤ (y.val p ρ).num then x.val p ρ else y.val p ρ := by
  simp only [clamp,conditional,guarded,List.cons_append,List.nil_append,
    List.forall_mem_cons,Term.eq,Term.holdsEq,Term.imp,Term.holdsImp,test,
    Term.valTest,Term.le,Term.holdsLe] at ok
  obtain ⟨check,read,cap,yes,no,out,_⟩ := ok
  rw [out]
  split
  · rename_i b
    have taken : (flag i).val p ρ = Term.yes.val p ρ := by simp [check,judged,b]
    exact (yes taken).trans (read taken)
  · rename_i b
    have taken : (flag i).val p ρ = Term.no.val p ρ := by simp [check,judged,b]
    exact (no taken).trans (cap taken)

def received : Term := .field 1 0 (pair 0)
def sent : Term := .field 1 1 (pair 0)
def nextReceived := sum received (word 1)
def nextSent := sum sent (word 2)

def first : List Term :=
  [ordered (pair 0),(word 1).range .U64,(pair 24).eq (.update 1 0 (pair 0) (word 10))] ++
    saturate received (word 1) 3

def second : List Term :=
  first ++ [(pair 25).eq (.update 1 1 (pair 24) (word 23))] ++
    saturate sent (word 2) 11 ++ clamp (word 18) (word 10) 19

def receivedResult := (Term.field 1 0 (pair 25)).eq (PairQuestions.smaller nextReceived (.int top))
def sentResult := (Term.field 1 1 (pair 25)).eq
  (PairQuestions.smaller nextSent (.field 1 0 (pair 25)))

def Valid (r : Rule) : Prop :=
  ∀ (p : Schema.Program) [Meaning] (ρ : Valuation),
    StatsRefinement.recognize p 2 = some layout →
    Fit p false (.Struct 1) ((pair 0).val p ρ) →
    (∀ h ∈ r.premises, h.holds p ρ) → r.conclusion.holds p ρ

variable (recognized : StatsRefinement.recognize p 2 = some layout)
  (fit : Fit p false (.Struct 1) ((pair 0).val p ρ))

include recognized fit in
theorem firstWrite (all : ∀ h ∈ first, h.holds p ρ) :
    ∃ r s, (pair 0).val p ρ = .node .record [.int r,.int s] ∧
      s ≤ min (r + ((word 1).val p ρ).num) top ∧
      (word 10).val p ρ = .int (min (r + ((word 1).val p ρ).num) top) ∧
      (pair 24).val p ρ = .node .record [.int (min (r + ((word 1).val p ρ).num) top),.int s] := by
  simp only [first,List.forall_mem_append,List.forall_mem_cons] at all
  obtain ⟨⟨old,increment,write,_⟩,steps⟩ := all
  obtain ⟨v,valid,seen⟩ := (StatsRefinement.realized_iff recognized fit).mp old
  obtain ⟨r,s,rfl,small,_,order⟩ := (StatsRefinement.valid_iff recognized).mp valid
  have root := StatsRefinement.seenPair seen
  have updated : (word 10).val p ρ = .int (min (r + ((word 1).val p ρ).num) top) := by
    have h := saturated steps
    simp [received,root] at h
    exact h
  have limit : r ≤ top := (between _ _ |>.mp small).2
  have pos : 0 ≤ ((word 1).val p ρ).num := (Term.holdsAnd.mp increment).1
  refine ⟨r,s,root,by omega,updated,?_⟩
  rw [Term.eq,Term.holdsEq,Term.valUpdate,root,updated] at write
  exact write

include recognized fit in
theorem secondWrite (all : ∀ h ∈ second, h.holds p ρ) :
    (invariant (pair 25)).holds p ρ ∧ receivedResult.holds p ρ ∧ sentResult.holds p ρ := by
  simp only [second,List.forall_mem_append,List.forall_mem_cons] at all
  obtain ⟨⟨⟨start,write,_⟩,more⟩,final⟩ := all
  obtain ⟨r,s,root,_,amount,prior⟩ := firstWrite recognized fit start
  have total : (word 18).val p ρ = .int (min (s + ((word 2).val p ρ).num) top) := by
    have h := saturated more
    simp [sent,root] at h
    exact h
  let a := min (r + ((word 1).val p ρ).num) top
  let b := s + ((word 2).val p ρ).num
  have capped : (word 23).val p ρ = .int (min b a) := by
    have cap : (word 23).val p ρ = _ := clamped final
    rw [total,amount,Image.numInt,Image.numInt] at cap
    rw [cap]
    split <;> apply congrArg Image.int <;> unfold a b <;> omega
  have now : (pair 25).val p ρ = .node .record [.int a,.int (min b a)] := by
    rw [Term.eq,Term.holdsEq,Term.valUpdate,prior,capped] at write
    exact write
  have hr : nextReceived.val p ρ = .int (r + ((word 1).val p ρ).num) := by
    simp [nextReceived,sum,received,numeric,root]
  have hs : nextSent.val p ρ = .int b := by simp [b,nextSent,sum,sent,numeric,root]
  have field : (Term.field 1 0 (pair 25)).val p ρ = .int a := by simp [now]
  refine ⟨by simp [invariant,StatsRefinement.invariant,now]; omega,?_,?_⟩
  · rw [receivedResult,Term.eq,Term.holdsEq,PairQuestions.smallerValue hr Term.valInt,field]
  · rw [sentResult,Term.eq,Term.holdsEq,PairQuestions.smallerValue hs field]
    simp [now]

def record : List Rule :=
  [fitsSub (word 1),fitsAdd received (word 1) 3, fitsSub (word 2),fitsAdd sent (word 2) 11,
   ⟨first,invariant (pair 24)⟩,⟨second,invariant (pair 25)⟩,
   ⟨second,invariant (pair 25)⟩,⟨second,receivedResult⟩,
   ⟨second,invariant (pair 25)⟩,⟨second,sentResult⟩]

omit [Meaning] in
theorem recordValid : ∀ r ∈ record, Valid r := by
  intro r mem
  simp only [record,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro q m σ recOK typed facts
  · exact subValid _ q σ facts
  · exact addValid _ _ _ q σ facts
  · exact subValid _ q σ facts
  · exact addValid _ _ _ q σ facts
  · obtain ⟨_,_,_,le,_,written⟩ := firstWrite recOK typed facts
    change (invariant (pair 24)).holds q σ
    simpa [invariant,StatsRefinement.invariant,written] using le
  · exact (secondWrite recOK typed facts).1
  · exact (secondWrite recOK typed facts).1
  · exact (secondWrite recOK typed facts).2.1
  · exact (secondWrite recOK typed facts).1
  · exact (secondWrite recOK typed facts).2.2

#print axioms recordValid
end Makoto.S1.HostLive.StaticFlow.EchoStats
