import HostPortRows
import HostBorrowFlow

/-! Tie both configuration readers to their shared parser in the host
    semantics. The ambient observation symbols start after the two
    functions of the checked specification. -/
namespace Makoto.S1.HostLive.StaticFlow.PortRows
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i count : Nat} {f : Func} {code : Block}
  {rows : List Obligation}

theorem fixed (verified : Bundle p) (base : Meaning) (eqs : Follows p base) (obs : Machine.Obs) :
    EchoModel.Exact (HostQuestions.Fixed.extend p obs base) := by
  intro xs bytes
  obtain ⟨decimal,port⟩ := verified.exactModel base eqs xs bytes
  refine ⟨fun i => ?_,port⟩
  exact (HostQuestions.Fixed.extendOriginal p obs base (j := 0)
    (by rw [verified.slots]; decide) _).trans (decimal i)

def Correct [Meaning] (p : Schema.Program) (i : Nat) (f : Func) (obs : Machine.Obs) :=
  ∀ args, Static.Admissible p f args → Goal.Requires p f args →
    ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ fuel,
      satisfies p i args input obs w b fuel true (Sequence.promises args)

theorem executes [m : Meaning] (verified : Bundle p) (reader : Caller p i count f code rows)
    (eqs : EchoModel.Exact m) (obs : Machine.Obs) (agree : HostQuestions.Fixed.Agrees p obs) :
    Correct p i f obs := by
  obtain ⟨g,body,questions,_,parse⟩ := verified.parse
  have leaf := parse eqs
  intro args typed pre input w b depth fuel
  apply functionIff.mp
  apply condition reader.selected (by simp) reader.fn reader.body typed depth
  · apply Sequence.borrowChecks reader.selected reader.fn agree reader.chain _ leaf.fn leaf.decl
      leaf.ordinary leaf.params leaf.slice leaf.finite leaf.body leaf.checked leaf.generated leaf.valid
    exact fun _ prep => Wrapper.initialPending reader.walk reader.body reader.valid typed pre prep
  · simp

def Safe (p : Schema.Program) (i count : Nat) :=
  ∃ f code rows, Caller p i count f code rows ∧
    ∀ base, Follows p base → ∀ obs, @Correct (HostQuestions.Fixed.extend p obs base) p i f obs

theorem safe (verified : Bundle p) (reader : ∃ f code rows, Caller p i count f code rows) :
    Safe p i count := by
  obtain ⟨f,code,rows,proof⟩ := reader
  refine ⟨f,code,rows,proof,?_⟩
  intro base eqs obs
  letI := HostQuestions.Fixed.extend p obs base
  exact executes verified proof (fixed verified base eqs obs) obs
    (HostQuestions.Fixed.extendAgrees p obs base)

theorem certified {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ (∃ base, Follows p base) ∧ Safe p 8 3 ∧ Safe p 9 4 := by
  obtain ⟨p,_,unique,verified⟩ := checked ok
  exact ⟨p,unique,verified.model,safe verified verified.listen,safe verified verified.limit⟩

#print axioms executes
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.PortRows
