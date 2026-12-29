import FrameReceiptWidth

/-! The observed producer of callback arguments supplies only the
    obligation ID, its typed weight vectors and the actual machine
    inputs. Regenerate the receipt bytes and requests independently.
    No decoder, syntax table or matrix is supplied by the caller. -/

namespace Makoto.S1.ScalarHost.Intake
open NativeProof RuntimeRefinement HostMatrixSource EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Execution

structure Invocation where
  cells : List Nat
  weights : List Nat
  columns : Nat

def Invocation.dispatch (i : Invocation) : Dispatch := .invoke i.cells i.weights i.columns

structure Record where
  id : String
  weights : List Weights
  calls : List Invocation

def issued (q : Request) : Dispatch := build q.1 q.2

def check (suggest : Suggest) (base : Bytes) (g : Goal) (r : Receipt) (o : Record) :
    Option Unit := do
  guard (o.id = g.id)
  let p ← suggest g r
  let x ← Verify.compile p g
  let c := candidate (r.expected base g) o.weights
  guard (EvidenceWire.canonical c = some r.bytes)
  let ms ← regen direct (prepared x) c
  guard (!ms.isEmpty && ms.length == o.weights.length)
  guard ((ms.zip o.weights).map issued = o.calls.map Invocation.dispatch)

variable {base : Bytes} {suggest : Suggest} {g : Goal} {r : Receipt} {o : Record}

theorem individual (baseWidth : base.length = 32) (goalWidth : r.digest.length = 32)
    (checked : check suggest base g r o = some ()) :
    o.id = g.id ∧
    original r.bytes = some (candidate (r.expected base g) o.weights) ∧
    o.calls.length = o.weights.length ∧ o.calls ≠ [] ∧
    ∃ qs, plan suggest base g r = some qs ∧ qs.map issued = o.calls.map Invocation.dispatch := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at checked
  obtain ⟨_,id,p,proposal,x,compiled,_,encoded,ms,generated,_,counts,issuedOk⟩ := checked
  have wire : EvidenceWire.canonical (candidate (r.expected base g) o.weights) = some r.bytes :=
    by simpa [guard] using encoded
  have read := recovered baseWidth goalWidth wire
  have same : (ms.zip o.weights).map issued = o.calls.map Invocation.dispatch :=
    by simpa [guard] using issuedOk
  have shape : ms ≠ [] ∧ ms.length = o.weights.length := by simpa [guard] using counts
  have count := congrArg List.length same
  simp [shape.2] at count
  refine ⟨by simpa [guard] using id,read,count.symm,?_,ms.zip o.weights,?_,same⟩
  · intro empty
    have zero : ms.length = 0 := by rw [shape.2,count,empty]; rfl
    exact shape.1 (List.length_eq_zero_iff.mp zero)
  · have size := ScalarHost.size wire
    simp only [plan,proposal,Option.bind_eq_bind,Option.bind_some,compiled]
    simp only [requests,guard,size,read,identityFields,wire,generated,
      Option.bind_eq_bind,Option.bind_some]
    simp [matchesField,candidate,shape.1,shape.2]

def compareAll (suggest : Suggest) (base : Bytes) :
    List Goal → List Receipt → List Record → Option Unit
  | [],[],[] => some ()
  | g::gs,r::rs,o::os => do
    check suggest base g r o
    compareAll suggest base gs rs os
  | _,_,_ => none

def arguments (os : List Record) : List Dispatch :=
  (os.flatMap Record.calls).map Invocation.dispatch

variable {gs : List Goal} {rs : List Receipt} {os : List Record}

theorem series (baseWidth : base.length = 32) (all : ∀ r ∈ rs, r.digest.length = 32)
    (seen : compareAll suggest base gs rs os = some ()) :
    os.map Record.id = gs.map Goal.id ∧
    ∃ qs, schedule suggest base gs rs = some qs ∧ qs.map issued = arguments os := by
  induction gs generalizing rs os with
  | nil =>
    cases rs <;> cases os <;> first | cases seen | contradiction
    exact ⟨rfl,[],rfl,rfl⟩
  | cons g gs ih =>
    cases rs with
    | nil => cases seen
    | cons r rs =>
      cases os with
      | nil => cases seen
      | cons o os =>
        simp only [compareAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
        obtain ⟨u,one,rest⟩ := seen
        cases u
        obtain ⟨id,_,_,_,head,first,issuedFirst⟩ :=
          individual baseWidth (all r List.mem_cons_self) one
        obtain ⟨ids,tail,later,issuedRest⟩ :=
          ih (fun r h => all r (List.mem_cons_of_mem _ h)) rest
        refine ⟨by simp [id,ids],head ++ tail,by simp [schedule,first,later],?_⟩
        simp only [List.map_append,issuedFirst,issuedRest,arguments,List.flatMap_cons]

def compare (route : Route) (prelude : Bytes) (x : Package) (os : List Record) : Option Unit := do
  let packet ← ScalarHost.inspect route prelude x
  compareAll route.suggest packet.base packet.goals packet.receipts os

variable {route : Route} {prelude : Bytes} {x : Package}

theorem complete (seen : compare route prelude x os = some ()) :
    ∃ qs, prepare route prelude x = some qs ∧ qs.map issued = arguments os := by
  obtain ⟨packet,inspected,ok⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨baseWidth,goals⟩ := widths inspected
  obtain ⟨_,qs,ready,all⟩ := series baseWidth goals ok
  exact ⟨qs,by simp [prepare,inspected,ready],all⟩

theorem unique {other : List Record} (first : compare route prelude x os = some ())
    (second : compare route prelude x other = some ()) : arguments os = arguments other := by
  obtain ⟨_,ready,computed⟩ := complete first
  obtain ⟨_,same,later⟩ := complete second
  cases Option.some.inj (ready.symm.trans same)
  exact computed.symm.trans later

run_cmd do
  checkNativeProofAxioms ``individual
  checkNativeProofAxioms ``series
  checkNativeProofAxioms ``complete
  checkNativeProofAxioms ``unique

end Makoto.S1.ScalarHost.Intake
