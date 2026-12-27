import HostTlsRows
import HostPairChecks
import HostIntegerEntry

/-! Credential loading evaluates the reported status and the output
    capacity before calling the local comparison helper. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsRows
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def Correct (p : Schema.Program) (f : Func) (steps : Nat) :=
  ∀ (base : Meaning) (obs : Machine.Obs) args, Static.Admissible p f args →
    @Goal.Requires (HostQuestions.Fixed.extend p obs base) p f args →
      ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
        (limit = false → 2 ≤ b.depth ∧ steps ≤ b.steps ∧ 10 * steps + 4 ≤ fuel) →
          Machine.VC.satisfies p 6 args input obs w b fuel limit
            (@Sequence.promises (HostQuestions.Fixed.extend p obs base) args)

theorem runs (bundle : Bundle p) (reader : Caller p f code rows) :
    Correct p f (Sequence.allowance 12 code) := by
  obtain ⟨g,body,questions,target⟩ := bundle.leaf
  intro base obs args good requires input w b depth limit fuel enough
  letI := HostQuestions.Fixed.extend p obs base
  have leaf := target
  apply functionIff.mp
  apply condition (bound := Sequence.allowance 12 code) reader.selected (by simp) reader.fn reader.body good depth
  · have start := fun s (prep : Calls.prepare p f args = some s) => reader.initial good requires prep
    rw [← leaf.cost]
    exact Sequence.pairChecks reader.selected reader.fn (HostQuestions.Fixed.extendAgrees p obs base)
      reader.chain start leaf.fn leaf.decl leaf.ordinary leaf.params leaf.finite leaf.body leaf.checked
      leaf.generated leaf.valid leaf.tree
  · intro total
    obtain ⟨room,steps,time⟩ := enough total
    exact ⟨⟨96,larger (by omega) reader.scan⟩,steps,time⟩

theorem certified {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p f code rows, (∀ q, Represents bs q ↔ q = p) ∧ Bundle p ∧ Caller p f code rows ∧
      Correct p f (Sequence.allowance 12 code) := by
  obtain ⟨p,_,unique,bundle⟩ := checked ok
  obtain ⟨f,code,rows,reader⟩ := bundle.caller
  exact ⟨p,f,code,rows,unique,bundle,reader,runs bundle reader⟩

#print axioms runs
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.TlsRows
