import PayloadPredict
import PayloadFixture

/-!
Compare allocation identities with the direct C observations. Empty
vectors use ID zero in a reply or bucket but emit no release event.
A missing reply is distinct from a returned empty vector.
-/
namespace NativeProof.PayloadReplay
open TableReplay (inputs reports)
open PayloadPredict (Chains run)
open PayloadFixture (supply)
open PayloadPool (names)
open PayloadFlow (Log fields)
open ObservedHistory (Four four)

structure Call where
  inside : List Nat
  caller : List Nat
  previous : Option Nat
  error : Bool
  buckets : Four (List (Nat × Nat))
  deriving DecidableEq

structure Observation where
  calls : List Call
  payload_cleanup : List (List Nat)
  deriving DecidableEq

private def serial (d : PayloadC.Raw) := (PayloadC.owner d).getD 0

def call (step : Chains × Log) : Call :=
  ⟨names step.2.inside, names step.2.caller, step.2.previous.map serial, step.2.error,
    four (fun i => (step.1 i).map (fun e => (serial e.1, serial e.2)))⟩

def cleanup (bs : Chains) :=
  names ((DropC.indices DropC.program).flatMap (fun i => fields (bs i)))

def observe (steps : List (Chains × Log)) : Observation :=
  ⟨steps.map call, [] :: steps.map (fun step => cleanup step.1)⟩

def recorded : Observation :=
  ⟨[@calls@],
   [@cleanup@]⟩

theorem confirmed :
    (run supply 0 HistoryTable.initial (fun _ => []) inputs reports).map observe = some recorded := by
  decide +kernel

theorem observed :
    ∃ steps, run supply 0 HistoryTable.initial (fun _ => []) inputs reports = some steps ∧
      observe steps = recorded :=
  Option.map_eq_some_iff.mp confirmed

run_cmd do
  checkNativeProofAxioms ``confirmed
  checkNativeProofAxioms ``observed

end NativeProof.PayloadReplay
