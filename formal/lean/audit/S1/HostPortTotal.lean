import HostPortTyped
import HostTimedChecks
import HostUniformBytes

/-! Both released environment readers return at depth two given enough
    steps and fuel. One deadline covers all admitted replies, including
    every byte string read by the parser. -/
namespace Makoto.S1.HostLive.StaticFlow.PortRows
open Schema Raw Full Goal Machine.VC IntegerEntry
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {ret : IntTy} {i count : Nat}

def Total (p : Schema.Program) (i : Nat) (ret : IntTy) :=
  ∀ base, Follows p base → ∀ obs, ∃ steps : Nat,
    ∀ input w (b : Raw.Budget), 2 ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, 10 * steps + 4 ≤ fuel →
        satisfies p i [] input obs w b fuel false (@result (HostQuestions.Fixed.extend p obs base) ret)

theorem terminates (verified : Bundle p) (signature : nullary p i ret = true)
    (reader : ∃ f code rows, Caller p i count f code rows) :
    Total p i ret := by
  obtain ⟨f,code,rows,proof⟩ := reader
  obtain ⟨g,body,questions,_,parse⟩ := verified.parse
  intro base follows obs
  letI := HostQuestions.Fixed.extend p obs base
  have agree := HostQuestions.Fixed.extendAgrees p obs base
  have leaf := parse (fixed verified base follows obs)
  obtain ⟨N,uniform⟩ := Sequence.uniformBytes leaf.decl leaf.params leaf.bytes leaf.finite
    leaf.body leaf.checked leaf.generated leaf.valid
  refine ⟨Sequence.allowance N code,?_⟩
  intro input w b depth steps fuel time
  obtain ⟨admitArgs,pre,_⟩ := IntegerEntry.entry signature proof.fn
  apply integerResult signature
  apply functionIff.mp
  apply condition proof.selected (by simp) proof.fn proof.body admitArgs (by omega)
  · apply Sequence.timedChecks proof.selected proof.fn agree proof.chain _ leaf.fn leaf.decl
      leaf.ordinary leaf.params leaf.slice leaf.finite leaf.body leaf.checked leaf.generated leaf.valid uniform
    exact fun _ prep => Wrapper.initialPending proof.walk proof.body proof.valid admitArgs pre prep
  · exact fun _ => ⟨⟨96,larger (by omega) proof.scan⟩,steps,time⟩

theorem complete {bs : List UInt8} (ok : entriesBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ (∃ base, Follows p base) ∧
      Entry p 8 .U16 ∧ Entry p 9 .U64 ∧ Total p 8 .U16 ∧ Total p 9 .U64 := by
  obtain ⟨p,_,unique,verified,listen,limit⟩ := entriesChecked ok
  exact ⟨p,unique,verified.model,ready listen (safe verified verified.listen),
    ready limit (safe verified verified.limit),terminates verified listen verified.listen,
    terminates verified limit verified.limit⟩

#print axioms terminates
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.PortRows
