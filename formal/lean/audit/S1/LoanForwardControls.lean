import LoanForwardBatch
import LoanForwardTrace

namespace Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
open NativeProof CoreJson Windows Sequence Forward
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

theorem origins : audited g tickets = true := by core_refl

theorem checked : ∀ q, CoreBytes.Projected raw Schema.decode q →
    Sequence.graph q = some g ∧ Forward.verify q g id tickets scripts = true ∧
      audited g tickets = true ∧ Covered q (g.env id) tickets scripts := by
  intro q same
  obtain ⟨graph,pass,_⟩ := receivedGuarantee q same
  exact ⟨graph,pass,origins,coverage pass origins⟩

theorem executed (l r : Row) : ∃ fn t, p.fns[9]? = some fn ∧
    Summary.Result (post (g.env id) scripts) (g.env id) 9 (sig 9) (input l r) t ∧
    t 0 = some (device (writtenLeft l) (writtenRight r)) ∧
    Trace p (g.env id) tickets 9 (sig 9) (scope fn) none none ((g.env id).code 9) (input l r) t := by
  have lookup : (g.env id).lookup 9 = some (sig 9) := by core_refl
  obtain ⟨fn,t,source,result,history⟩ :=
    (checked p projected).2.2.2.2 _ _ lookup _ (admitted l r)
  exact ⟨fn,t,source,result,result.summary.2.2.trans (writes l r),history⟩

namespace Controls

theorem dropped : item p g id tickets
    (fun i => if i = 9 then [a,c,b,a,a,c,b] else scripts i) 9 = false := by core_refl

theorem reversed : item p g id tickets
    (fun i => if i = 8 then [a,b,c,a] else scripts i) 8 = false := by core_refl

theorem flatRank : item p g (fun _ => 0) tickets scripts 7 = false := by core_refl

theorem missing : item p g id
    (fun i n => if i = 7 ∧ n = 1 then none else tickets i n) scripts 7 = false := by core_refl

theorem previous : route (some 0) ticket3.raw = true ∧
    route (some 1) ticket3.raw = false ∧ route none ticket3.raw = false := by
  exact ⟨rfl,rfl,rfl⟩

def stale : Ticket :=
  { ticket3 with raw := { ticket3.raw with binders := ["x0_d","cw1_0","x1_d"] } }

theorem wrongName : audited g (table ticket1 ticket2 stale) = false := by core_refl

theorem projectedArgument : childId {plan 6 with loans := [⟨0,⟨0,[.field 0]⟩,true,false⟩]} = none := by rfl

end Controls
end Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
