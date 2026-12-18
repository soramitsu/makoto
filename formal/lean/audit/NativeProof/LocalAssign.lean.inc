import LocalCode
import LocalTrace

/-!
Compute the intermediate descriptor words from the instructions
projected from the C helpers. A call supplies its key and value, the
first transfer's saved field(s) and an empty vector. No intermediate
sample supplies a word to the execution.
-/
namespace NativeProof.LocalAssign
open LocalPlan (Row plan)
open LocalRoute (program check)
open LocalCode (Instr Image Inputs code image canonical run)
open LocalPorts (Samples Data)
open LocalLive (Sample)
open Arena (State Event)
open PlainTrace (Frame)

def paths : List (List Instr) :=
@paths@

def model (kind : Nat) := program ⟨kind,0,0,0,0,0,0,0⟩

theorem projection :
    paths.length = 5 ∧ paths.map List.length = [5,12,8,23,25] ∧
    ∀ k ∈ List.range 5, paths[k]? = some ((model k).map code) ∧
      check [] (model k) = true ∧ (model k).all canonical = true := by
  decide +kernel

-- Addresses, owners and clocks do not affect the shape of a copy
-- path once the branch has been chosen.
theorem shape (r : Row) (env : Inputs) (kind : r.kind < 5) :
    (program r).map code = (model r.kind).map code ∧
    (program r).map (image env) = (model r.kind).map (image env) := by
  rcases r with ⟨k,key,value,first,prior,start,ready,finish⟩
  change k < 5 at kind
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with h | h | h | h | h <;> subst k <;> exact ⟨rfl,rfl⟩

theorem execute (r : Row) (env : Inputs) (kind : r.kind < 5) :
    paths[r.kind]? = some ((program r).map code) ∧
    (paths[r.kind]?.bind (run env [])) = some ((program r).map (image env)) := by
  obtain ⟨projected, valid, normal⟩ := projection.2.2 r.kind (List.mem_range.mpr kind)
  obtain ⟨same, output⟩ := shape r env kind
  rw [projected, same, output, Option.bind_some]
  exact ⟨rfl,LocalCode.replay env valid normal⟩

def observed (x : Sample) : Image := (x.site,x.words)

variable {s : State} {es : List Event} {r : Row} {f : Frame} {ops : Data} {xs : Samples}

theorem points (seen : LocalTrace.Reached s es r f ops xs) :
    xs.map observed = (program r).map (image (LocalPorts.value xs ops)) := by
  apply List.ext_getElem
  · simp [seen.points.1]
  · intro i left right
    simp only [List.length_map] at left right
    have lt : i < ((program r).zip xs).length := by rw [List.length_zip]; omega
    have h := seen.points.2 _ (List.getElem_mem lt)
    rw [List.getElem_zip] at h
    exact (List.getElem_map ..).trans ((Prod.ext h.1.symm h.2.2.2.1).trans (List.getElem_map ..).symm)

def instructions := plan.flatMap (fun r => paths[r.kind]?.getD [])
def operands := instructions.flatMap Prod.snd

theorem inventory :
    (∀ r ∈ plan, r.kind < 5) ∧ instructions.length = 548 ∧ operands.length = 693 ∧
    (operands.filter (fun p => p.1 == 0)).length = 106 ∧
    (operands.filter (fun p => p.1 != 0)).length = 587 := by
  decide +kernel

def Verified (calls : ArenaTrace.Groups) (fs : List Frame) (ts : TransferOrigin.Stream)
    (ls : List Samples) : Prop :=
  ∀ (n : Nat) (data : Data), ts[n]? = some data →
    ∃ row samples mid events frame path, plan[n]? = some row ∧ ls[n]? = some samples ∧
      calls[n]? = some events ∧ fs[n]? = some frame ∧
      LocalTrace.Reached mid events row frame data samples ∧
      paths[row.kind]? = some path ∧ path = (program row).map code ∧
      run (LocalPorts.value samples data) [] path = some (samples.map observed)

theorem verify {calls : ArenaTrace.Groups} {fs : List Frame} {ts : TransferOrigin.Stream}
    {ls : List Samples} (ok : LocalTrace.Verified calls fs ts ls) :
    Verified calls fs ts ls := by
  intro n ops data
  obtain ⟨row,events,frame,samples,mid,here,atCall,atFrame,atSamples,_,seen⟩ := ok n ops data
  have kind := inventory.1 row (List.mem_of_getElem? here)
  obtain ⟨matchPath, ran⟩ := execute row (LocalPorts.value samples ops) kind
  rw [matchPath, Option.bind_some, ← points seen] at ran
  exact ⟨row,samples,mid,events,frame,_,here,atSamples,atCall,atFrame,seen,matchPath,rfl,ran⟩

run_cmd do
  checkNativeProofAxioms ``projection
  checkNativeProofAxioms ``shape
  checkNativeProofAxioms ``execute
  checkNativeProofAxioms ``points
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``verify

end NativeProof.LocalAssign
