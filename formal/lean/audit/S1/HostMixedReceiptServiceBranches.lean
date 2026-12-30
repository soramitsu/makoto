import HostMixedReceiptBranches

/-! Scalar questions for a full and a short send. The service
    proof uses the original host rules independently of these
    arithmetic path conditions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Misc
open NativeProof EvidenceReplay

namespace Projection

def cap := num 4096
def signed (x : Term) := [(num (-9223372036854775808)).le x,x.le (num 9223372036854775807)]

/-- Both service obligations carry the same facts about the receive
    window and the counter entering the send loop. -/
def receive : List Term :=
  let used := v 6
  let rounds := v 7
  let capacity := v 9
  let count := v 10
  let endAt := v 12
  let after := v 13
  signed (v 4) ++ size (v 5) ++ size used ++ size rounds ++ [used.le cap,
    rounds.lt (num 1000000),(v 8).eq (add rounds (num 1))] ++
  size (v 8) ++ [capacity.eq (sub cap used)] ++ size capacity ++ signed count ++
  [(num (-4095)).le count,sign count,count.le capacity,endAt.eq (add used capacity),
    used.le endAt,endAt.le cap,(v 11).eq (sub endAt used),(num 0).lt count,
    count.le maxSize,after.eq (add used count)] ++ size after

def room (put total : Term) :=
  let used := v 14
  size used ++ size put ++ [total.eq (add put used),total.le cap,(num 0).lt used,used.le cap]

def frame (k len pred : Term) (positive : Bool) :=
  size k ++ [k.le len,k.le cap] ++ (if positive then [(num 0).lt k] else []) ++
    [k.lt maxSize,pred.eq (sub k (num 1))]

def sumEq := (v 3).eq (add (v 1) (v 2))

/-- A completed send updates the two halves of the capacity invariant
    by adding and subtracting the same frame length. -/
def preserved : List Obligation :=
  let k := v 17
  let put := v 15
  let used := v 14
  let done := v 1
  let left := v 2
  [failed 23 ([sumEq,cap.lt (v 3)] ++ receive ++ room put (v 16) ++
    frame k (v 18) (v 19) false ++ size (v 21) ++ signed (v 22) ++
    [(v 23).eq (add k (num 1)),done.eq (add put k)] ++ size done ++
    [left.eq (sub used k)] ++ size left)]

def complete : List Term :=
  let k := v 2
  let attempts := v 18
  let last := v 19
  frame k (v 16) (v 17) true ++ size attempts ++ signed last ++
    [(num 0).lt attempts,(num (-4095)).le last,(num 0).lt last,
     (v 20).eq (add k (num 1)),attempts.le (v 20),last.le k,attempts.le k]

def partialSend : List Term :=
  let sent := v 2
  let k := v 16
  let attempts := v 19
  let last := v 20
  frame k (v 17) (v 18) true ++ size sent ++ size attempts ++ signed last ++
    [sent.le k,(num 0).lt attempts,sent.lt k,(num (-4095)).le last,last.le (num 0),
     (v 21).eq (add sent (num 1)),attempts.le (v 21),last.le sent]

/-- Check both possible overflow directions for the complete and
    short send paths. The last path within each is already closed. -/
def overflow (n : Nat) (outcome : List Term) : List Obligation :=
  let facts := receive ++ room (v 1) (v 15) ++ outcome
  [failed n ([sumEq,sign (v 3),maxSize.lt (v 3)] ++ facts),
   failed n ([sumEq,(v 3).lt (num 0),(v 3).le maxSize] ++ facts),closed 0]

def advance := overflow 20 complete ++ overflow 21 partialSend

/-- The sent count increases by the same amount as the buffer
    decreases. A violation of the combined bound would already
    have been a violation on entry. -/
theorem preservedValid [Meaning] {p : Schema.Program} {h : Obligation}
    (mem : h ∈ preserved) : h.Valid p := by
  simp only [preserved,List.mem_singleton] at mem
  subst h
  apply impossible
  intro ρ hs
  have sum := hs sumEq (by simp)
  have high := hs (cap.lt (v 3)) (by simp)
  have entry := hs ((v 16).eq (add (v 15) (v 14))) (by simp [room])
  have bound := hs ((v 16).le cap) (by simp [room])
  have sent := hs ((v 1).eq (add (v 15) (v 17))) (by simp)
  have left := hs ((v 2).eq (sub (v 14) (v 17))) (by simp)
  simp only [sumEq,Term.eq,Term.holdsEq] at sum entry sent left
  simp only [cap,num,Term.lt,Term.le,Term.holdsLt,Term.holdsLe,sum,entry,sent,left,
    add,sub,Term.valBin,Term.valInt,numeric,Image.numInt] at high bound
  omega

end Projection
end Receipts.Misc

#print axioms Receipts.Misc.Projection.preservedValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
