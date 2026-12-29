import HostPortEntries
import HostPortRun

/-! Explicit zero-argument entries, with no caller hypotheses. Retain
    the actual postconditions and the integer's declared range. -/
namespace Makoto.S1.HostLive.StaticFlow.PortRows
open Schema Raw Full Goal Machine.VC IntegerEntry
set_option autoImplicit false

variable {p : Schema.Program} {ret : IntTy} {i count : Nat}

def result [Meaning] (ret : IntTy) : Contract :=
  fun q f c m u v => Sequence.promises [] q f c m u v ∧ integer ret v

def Entry (p : Schema.Program) (i : Nat) (ret : IntTy) :=
  ∀ base, Follows p base → ∀ obs input w (b : Raw.Budget), 0 < b.depth → ∀ fuel,
    satisfies p i [] input obs w b fuel true (@result (HostQuestions.Fixed.extend p obs base) ret)

theorem ready (signature : nullary p i ret = true) (proof : Safe p i count) :
    Entry p i ret := by
  obtain ⟨f,_,_,reader,sat⟩ := proof
  intro base follows obs input w b depth fuel
  letI := HostQuestions.Fixed.extend p obs base
  have start := IntegerEntry.entry signature reader.fn
  exact integerResult signature (sat base follows obs [] start.1 start.2.1 input w b depth fuel)

theorem typed {bs : List UInt8} (ok : entriesBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ (∃ base, Follows p base) ∧
      Entry p 8 .U16 ∧ Entry p 9 .U64 := by
  obtain ⟨p,_,unique,verified,listen,limit⟩ := entriesChecked ok
  exact ⟨p,unique,verified.model,ready listen (safe verified verified.listen),
    ready limit (safe verified verified.limit)⟩

#print axioms typed
end Makoto.S1.HostLive.StaticFlow.PortRows
