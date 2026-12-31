import DataFuelStream
import OctetComplete

/-! The Windows Octet reader starts at declaration six. The submitted
    package proof and the byte interpreter use the same program for
    every stream, including an immediate end of input. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Schema
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6800000

def runReader (b : Budget) (n : Nat) (input : Calls.Oracle) : Calls.Result :=
  Calls.streamedEntry core 6 [] b n input

theorem sameReader (b : Budget) (n : Nat) (input : Calls.Oracle) :
    runReader b n input = Calls.enter program 6 [] b n input :=
  (Calls.verifiedEntry packageAccepted).2 6 [] b n input

theorem readerRuns (input : Calls.Oracle) :
    (∀ b n, (∃ out, runReader b n input = .success out ∧
      Calls.Ensures program 6 [] b n out input ∧ out.value.live = true ∧
      fits program false 64 (.Int .U8) out.value = true) ∨
      ∃ site ticks, runReader b n input = .rejected .limit site ticks) ∧
    (∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ n, rank b (⟨Raw.start machine 6 (reader.body.getD []),[],0⟩ : Config Window) < n →
        ∃ out, runReader b n input = .success out ∧
          Calls.Ensures program 6 [] b n out input) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have slot : program.fns[6]? = some reader := rfl
  have active : reader.body = some (reader.body.getD []) := rfl
  have params : reader.params = [] := rfl
  have pre : reader.requires = [] := rfl
  have good : Static.Admissible program reader [] := by constructor <;> simp [params]
  have req : Requires program reader [] := by simp [Requires,Within,pre]
  obtain ⟨safe,total⟩ := Calls.verifiedRuns packageAccepted slot active good req input
  constructor
  · intro b n
    rcases safe b n with ⟨out,ok,_,ensures⟩|cut
    · refine .inl ⟨out,ok,ensures,?_⟩
      obtain ⟨f,c,s,r,began,_,_,_,_,live,typed,_⟩ := ensures
      cases Option.some.inj (began.2.1.symm.trans slot)
      exact ⟨live,typed⟩
    exact .inr cut
  obtain ⟨deep,long,runs⟩ := total rfl
  refine ⟨deep,long,?_⟩
  intro b depth steps n enough
  obtain ⟨out,hit,_,ensures⟩ := runs b depth steps n enough
  exact ⟨out,hit,ensures⟩

#print axioms sameReader
#print axioms readerRuns
end Makoto.S1.Raw.Full.Goal.Cert.Octet
