import DataCallBytes
import DataErasedLimits
import DataErasedTableEntry

/-! Every budget and fuel level of a checked table transfers back to
    the full program. The oracle, trace, advice choices, final state
    and exact resource failures agree at the original entry. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7100000

variable {p : Program} {f : Func} {keep : Nat → Bool} {level : Nat → Nat}
    {i fuel n : Nat} {rows : Rows} {args : List Value} {code : Block}
    {input : Calls.Oracle} {rule : Calls.Rule} {b : Budget} {bs : List UInt8}

theorem sameOutcome {q : Program} {Q : Store → Value → Prop}
    (extend : Calls.Extend.Agrees q p)
    (safe : Ends Q (Calls.enter q i args b n input)) :
    Calls.enter p i args b n input = Calls.enter q i args b n input := by
  cases result : Calls.enter q i args b n input with
  | success out => exact Calls.Extend.enter extend result
  | rejected error site ticks =>
    rw [result] at safe
    change error = .limit at safe
    subst error
    exact Calls.Extend.rejectedEntry extend (by decide) result

variable [Meaning]

structure AllBudgets (p : Program) (f : Func) (keep : Nat → Bool) (i : Nat)
    (args : List Value) (b : Budget) (n : Nat) (input : Calls.Oracle) : Prop where
  same : Calls.enter p i args b n input = Calls.enter (retain p keep) i args b n input
  transcript : Transcript (Calls.enter p i args b n input)
    (Calls.enter (table (retain p keep)) i args b n input)
  safe : Ends (Promises (table (retain p keep)) (layout f) args) (Calls.enter p i args b n input)

theorem everyBudget (law : Goal.Lawful rule) (ok : inspect rule (retain p keep) level fuel = some rows)
    (valid : All (table (retain p keep)) rows) (enabled : keep i = true)
    (index : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires (table (retain p keep)) (layout f) args)
    (b : Budget) (n : Nat) (input : Calls.Oracle) : AllBudgets p f keep i args b n input := by
  have fine := safeTable (b := b) (n := n) (input := input) law ok valid
    (selected index enabled) body (admissible good) pre
  have restore := sameOutcome (retained p keep) fine
  exact ⟨restore,by rw [restore]; exact entry _ _ _ _ _ _,by rw [restore]; exact fine⟩

theorem fromBytesAt {k : Nat} (read : decodeAt k bs = some p)
    (law : Goal.Lawful rule) (ok : inspect rule (retain p keep) level fuel = some rows)
    (valid : All (table (retain p keep)) rows) (enabled : keep i = true)
    (index : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires (table (retain p keep)) (layout f) args)
    (b : Budget) (n : Nat) :
    Transcript (Calls.entryAt k bs i args b n) (Calls.enter (table (retain p keep)) i args b n) ∧
      ((∃ out, Calls.entryAt k bs i args b n = .success out ∧
        Promises (table (retain p keep)) (layout f) args out.memory.live.store out.value ∧
        Calls.Ensures p i args b n out) ∨
       ∃ site ticks, Calls.entryAt k bs i args b n = .rejected .limit site ticks) := by
  have both := everyBudget law ok valid enabled index body good pre b n Calls.noInput
  rw [Calls.entryRead read]
  refine ⟨both.transcript,?_⟩
  have fine := both.safe
  cases run : Calls.enter p i args b n with
  | success out =>
    rw [run] at fine
    exact .inl ⟨out,rfl,fine,Calls.ensured run⟩
  | rejected error site ticks =>
    rw [run] at fine
    change error = .limit at fine
    exact .inr ⟨site,ticks,by rw [fine]⟩

#print axioms sameOutcome
#print axioms everyBudget
#print axioms fromBytesAt
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
