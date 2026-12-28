import HostStep
import HostArgList
import DataCallConserve

/-! The ordinary write set accounts for both destinations of a host
    operation. A buffer write requires an actual exclusive operand. -/
namespace Makoto.S1.HostLive
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {f : Func} {k : StmtKind} {s t : Store}
  {a : Site} {i : Nat} {obs : Host.Observe Inputs} {r : Host.Reply} {w u : Effects.World}

theorem writes (ready : prepare p f s k = some a) (outside : i ∉ Calls.touched k) :
    i ≠ a.dst ∧ a.slot ≠ some i := by
  have ok := prepared ready
  constructor
  · obtain ⟨args,rfl,_⟩ := ok.arguments
    intro eq
    exact outside (by simp [Calls.touched,eq])
  · intro eq
    obtain ⟨before,after,rfl,_⟩ := ok.outputSplit eq
    exact outside (by simp [Calls.touched,List.flatMap_append,Calls.claimed])

theorem outsideCall (outside : i ∉ Calls.touched k)
    (ran : step p f k obs s w r = some (t,u)) :
    Calls.Same i s t ∧ t.tickets = s.tickets ∧ t.retired = s.retired := by
  cases ready : prepare p f s k with
  | none => simp [step,ready] at ran
  | some a =>
    have result := (safe ready ran).store
    obtain ⟨dest,buffer⟩ := writes ready outside
    exact ⟨⟨result.length,result.other i dest buffer⟩,result.tickets,result.retired⟩

#print axioms outsideCall
end Makoto.S1.HostLive
