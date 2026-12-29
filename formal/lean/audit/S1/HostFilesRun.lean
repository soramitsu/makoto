import HostFilesRows
import HostValueChecks
import HostIntegerEntry

/-! The byte caller has no entry parameters or preconditions. A call
    into its two-statement callee needs one extra stack frame. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesRows
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def result [Meaning] : Contract :=
  fun q g c m u v => Sequence.promises [] q g c m u v ∧ IntegerEntry.integer .U8 v

def Correct (p : Schema.Program) (steps : Nat) :=
  ∀ base obs input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
    (limit = false → 2 ≤ b.depth ∧ steps ≤ b.steps ∧ 10 * steps + 4 ≤ fuel) →
      Machine.VC.satisfies p 6 [] input obs w b fuel limit (@result (HostQuestions.Fixed.extend p obs base))

theorem runs (bundle : Bundle p) (reader : Caller p f code rows) :
    Correct p (Sequence.allowance 2 code) := by
  obtain ⟨g,body,questions,target⟩ := bundle.leaf
  intro base obs input w b depth limit fuel enough
  letI := HostQuestions.Fixed.extend p obs base
  have leaf := target
  obtain ⟨good,requires⟩ := reader.entry
  have signature : IntegerEntry.nullary p 6 .U8 = true := by
    simp [IntegerEntry.nullary,reader.fn,reader.params,reader.requires,reader.ret]
  apply IntegerEntry.integerResult signature
  apply functionIff.mp
  apply condition (bound := Sequence.allowance 2 code) reader.selected (by simp) reader.fn reader.body good depth
  · have start := fun s (prep : Calls.prepare p f [] = some s) => reader.initial good requires prep
    rw [← leaf.size]
    exact Sequence.valueChecks reader.selected reader.fn (HostQuestions.Fixed.extendAgrees p obs base)
      reader.chain start leaf.fn leaf.decl leaf.ordinary leaf.params leaf.finite leaf.body leaf.checked
      leaf.generated leaf.valid leaf.line
  · intro total
    obtain ⟨room,steps,time⟩ := enough total
    exact ⟨⟨96,larger (by omega) reader.scan⟩,steps,time⟩

theorem certified {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p f code rows, (∀ q, Represents bs q ↔ q = p) ∧ Bundle p ∧ Caller p f code rows ∧
      Correct p (Sequence.allowance 2 code) := by
  obtain ⟨p,_,unique,bundle⟩ := checked ok
  obtain ⟨f,code,rows,reader⟩ := bundle.caller
  exact ⟨p,f,code,rows,unique,bundle,reader,runs bundle reader⟩

#print axioms runs
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.FilesRows
