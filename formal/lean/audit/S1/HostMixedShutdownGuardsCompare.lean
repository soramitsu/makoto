import HostMixedShutdownGuardsWords

/-! Derive the four simple comparison samples and the true
    arm of the short-circuit frame test. No assumption about
    a Boolean flag remains after the source writes. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal
variable {s : Store} {i j n k flag : Nat} {f : Func} {d e : Change}
    {rv : Schema.Rvalue} {v : Full.Value}
variable {x : Sample} {fid site : Nat}

theorem readOf (atSlot : s.locals[flag]? = some (bit x.take))
    (value : sample s fid site flag = some x) :
    read s fid site (.Copy flag) = some x := by
  simp [read,value,atSlot,guard]

theorem receive (old : s.locals[6]? = some (number n .U64))
    (ran : perform f s (.Let 7 HostLive.EchoExit.guardValue) = .ok d) :
    read d.data 7 3 (.Copy 7) = some (.receive n) := by
  obtain ⟨flag,keep⟩ := write ran (available old)
  apply readOf flag
  have here := natural ((keep 6 (by decide)).trans old)
  simp [sample,here]

theorem drain (used : s.locals[5]? = some (number n .Usize))
    (ran : perform f s (.Let 19 (.Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize)))) = .ok d) :
    read d.data 7 22 (.Copy 19) = some (.drain n) := by
  obtain ⟨flag,keep⟩ := write ran (nonzero used)
  apply readOf flag
  have here := natural ((keep 5 (by decide)).trans used)
  simp [sample,here]

theorem send (sent : s.locals[4]? = some (number n .Usize))
    (total : s.locals[2]? = some (number k .Usize))
    (ran : perform f s (.Let 5 (.Binary .Lt (.Copy 4) (.Copy 2))) = .ok d) :
    read d.data 5 1 (.Copy 5) = some (.send n k) := by
  obtain ⟨flag,keep⟩ := write ran (less sent total)
  apply readOf flag
  have a := natural ((keep 4 (by decide)).trans sent)
  have b := natural ((keep 2 (by decide)).trans total)
  simp [sample,a,b]

theorem shift (index : s.locals[6]? = some (number n .Usize))
    (count : s.locals[5]? = some (number k .Usize))
    (ran : perform f s (.Let 7 (.Binary .Lt (.Copy 6) (.Copy 5))) = .ok d) :
    read d.data 6 4 (.Copy 7) = some (.shift n k) := by
  obtain ⟨flag,keep⟩ := write ran (less index count)
  apply readOf flag
  have a := natural ((keep 6 (by decide)).trans index)
  have b := natural ((keep 5 (by decide)).trans count)
  simp [sample,a,b]

theorem copyBit {yes : Bool} (slot : s.locals[i]? = some (bit yes)) :
    compute s (.Use (.Copy i)) = .ok (bit yes,s) := by
  rw [compute,EchoReceive.copy slot (EchoReceive.bitLive _) (EchoReceive.bitFree _)]
  rfl

theorem frame (index : s.locals[2]? = some (number n .Usize))
    (cap : s.locals[1]? = some (number bytes .Usize))
    (cmp : perform f s (.Let 6 (.Binary .Lt (.Copy 2) (.Copy 1))) = .ok d)
    (ran : perform f d.data (.Let 5 (.Use (.Copy 6))) = .ok e) :
    read e.data 20 1 (.Copy 5) = some (.frame n) := by
  obtain ⟨result,prior⟩ := write cmp (less index cap)
  obtain ⟨flag,keep⟩ := write ran (copyBit result)
  apply readOf flag
  have a := natural ((keep 2 (by decide)).trans ((prior 2 (by decide)).trans index))
  have b := natural ((keep 1 (by decide)).trans ((prior 1 (by decide)).trans cap))
  simp [sample,a,b,guard]

#print axioms readOf
#print axioms receive
#print axioms drain
#print axioms send
#print axioms shift
#print axioms copyBit
#print axioms frame
end Makoto.S1.Raw.EchoBudget.Guards
