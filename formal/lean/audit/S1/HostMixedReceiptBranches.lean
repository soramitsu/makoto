import HostMixedReceiptRoutes

/-! Scalar counterexample cases after resolving the port parser and
    the shift invariant. Generate questions from terms in declaration
    order, without taking any coefficients or weights from a receipt.
    Original non-scalar claims are checked separately by Misc.valid. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Misc
open NativeProof EvidenceReplay

namespace Projection

def v (i : Nat) : Term := .var (.free i .MathInt)
def num (i : Int) : Term := .int i
def sub (a b : Term) : Term := .bin .sub a b
def add (a b : Term) : Term := .bin .add a b
def maxSize := num 18446744073709551615
def sign (t : Term) := (num 0).le t
def size (t : Term) := [sign t,t.le maxSize]

/-- A branch fails exactly when all its path conditions hold. The
    reflexive identities retain every declared column, even when a
    later simplification drops all its non-zero occurrences. -/
def failed (n : Nat) (hyps : List Term) : Obligation :=
  let ids := List.range' 1 n
  { site := none, cls := .postcondition
    binders := ids.map fun i => ⟨i,.MathInt,.result⟩
    hyps := (ids.map fun i => (add (v i) (num 0)).eq (v i)) ++ hyps
    claim := .prop false }

def hints : Scheduler.Hints := ⟨fun _ => false,fun _ _ => false,fun _ => false⟩

/-- Arithmetic after rejecting empty or overlong digit strings.
    The invalid-length cases use the two opposite branches of the
    first short-circuit test. -/
def rejectLength : List Obligation :=
  let n := v 1
  let common := size n ++ [(v 2).eq n,sign (v 8),(num 1).le n,n.le (num 5)]
  [failed 8 (common ++ [sign (v 3),sign (v 4),n.le (num 0)]),
   failed 8 (common ++ [(v 3).lt (num 0),sign (v 7),sign (v 6),
    (num 5).lt (v 5),(v 5).le maxSize,sign (v 5),(v 5).eq n,(num 0).lt n])]

def nonempty : List Term :=
  size (v 1) ++ [(v 2).eq (v 1),(num 1).le (v 1)]

def initial : List Term :=
  let n := v 1
  nonempty ++ [(v 3).eq n,n.le (num 5),(v 4).eq (num 0),(v 5).eq (num 0),
    (v 6).eq n,(v 7).eq n,(v 8).eq (num 0)]

def closed (n : Nat) : Obligation :=
  {failed n [] with claim := (num 0).eq (num 0)}

/-- The recursive call advances from a nonnegative index. The
    remaining equality reduces to a reflexive arithmetic question. -/
def decimalStep : List Obligation :=
  [failed 15 ([(v 10).le (num (-1))] ++ initial ++ [(v 9).le (num 4294967295),sign (v 10)]),
   closed 0]

/-- Exclude the empty and overlong inputs, then cover each indexed
    digit and the lower, upper and equality checks on the payload. -/
def acceptedPort : List Obligation :=
  let n := v 1
  let acc := v 9
  let i := v 10
  let index := v 13
  let digit := v 14
  let value := v 14
  let entry := initial ++ [sign acc,acc.le (num 4294967295)] ++ size i ++ [i.le n]
  let exit := [acc.le (num 99999),n.le i,(num 1).le acc,(v 11).eq acc,
    acc.le (num 65535),(v 12).eq acc]
  let result := entry ++ [value.eq (v 13)] ++ exit ++ [acc.eq (v 13)]
  [failed 12 ((n.le (num 0)) :: nonempty),closed 12,
   failed 14 (i.le index :: entry ++ exit ++ [sign index,index.lt n,digit.le (num 255),sign digit]),
   failed 14 (value.le (num 0) :: result),
   failed 14 ((num 65535).lt value :: result),
   failed 14 (result ++ [acc.lt value]),
   failed 14 (result ++ [value.le acc,value.lt acc])]

/-- For the prefix copy, the first two equalities are reflexive
    after read-over-write. In the third case a fresh witness strictly
    beyond the changed index cannot be below the successor. -/
def copyStep : List Obligation :=
  let len := v 1
  let k := v 2
  let used := v 3
  let remaining := sub used k
  let updatedLen := v 8
  let i := v 9
  let next := add i (num 1)
  let fromIndex := add i k
  let j := v 17
  let facts := size len ++ size k ++ size used ++ [used.le len,(v 4).eq (num 0),
    (v 5).eq remaining,(v 6).eq remaining] ++ size remaining ++
    [(v 7).eq (num 0),updatedLen.eq len,i.le remaining,i.lt remaining,sign (v 10),
     (v 11).eq i,(v 12).eq next,(v 13).eq next,next.le maxSize,(v 14).eq i] ++
    size i ++ [i.lt updatedLen,(v 15).eq fromIndex,(v 16).eq fromIndex] ++
    size fromIndex ++ [fromIndex.lt updatedLen] ++ size updatedLen ++
    [sign next,next.le remaining,sign j,j.lt next,i.lt j]
  [closed 17,closed 17,failed 17 (i.le j :: facts),closed 0]

theorem closedValid [Meaning] {p : Schema.Program} (n : Nat) : (closed n).Valid p := by
  intro ρ _ _
  rw [closed,Term.eq,Term.holdsEq]

theorem impossible [Meaning] {p : Schema.Program} {n : Nat} {hs : List Term}
    (conflict : ∀ ρ, (∀ h ∈ hs, h.holds p ρ) → False) : (failed n hs).Valid p := by
  intro ρ _ known
  exact (conflict ρ (fun h mem => known _ (List.mem_append_right _ mem))).elim

/-- Independently exclude a missing copy between the source index
    and its immediate successor. -/
theorem copyValid [Meaning] {p : Schema.Program} {h : Obligation}
    (mem : h ∈ copyStep) : h.Valid p := by
  simp only [copyStep,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact closedValid _
  · exact closedValid _
  · apply impossible
    intro ρ hs
    have before := hs ((v 17).lt (add (v 9) (num 1))) (by simp)
    have after := hs ((v 9).lt (v 17)) (by simp)
    simp only [add,num,Term.lt,Term.holdsLt,Term.valBin,Term.valInt,numeric,Image.numInt] at before after
    omega
  exact closedValid _

end Projection
end Receipts.Misc

#print axioms Receipts.Misc.Projection.copyValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
