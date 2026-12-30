import DataErasedTableFailures
import DataErasedCurrencyBytes

/-! Recover the exact public capacity disjunction. No budget assumption
    is needed for safety. Every admitted run returns the canonical amount
    or reaches a resource limit at the same place as the proof table. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000
attribute [local instance] money

def Allowed (m : Int) (xs : List UInt8) : Prop :=
  0 < m ∧ m ≤ 340282366920938463463374607431768211455 ∧ xs.length < 2^64 ∧
    (40 ≤ xs.length ∨ extent m ≤ xs.length)

variable {p : Program} {f : Func} {bs : List UInt8} {fuel : Nat} {code : Block}
    {m : Int} {xs : List UInt8}

theorem capacityExact : Allowed m xs ↔ ValidInput m xs := by
  constructor
  · rintro ⟨pos,bound,small,space⟩
    refine ⟨pos,bound,small,?_⟩
    have width := Decimal.boundedWidth (n := m/100) (by unfold Decimal.limit;omega)
    unfold extent at *
    omega
  · rintro ⟨pos,bound,small,space⟩
    exact ⟨pos,bound,small,.inr space⟩

def Answer (bs : List UInt8) (p : Program) (f : Func) (m : Int) (xs : List UInt8)
    (b : Budget) (n : Nat) : Prop :=
  ∃ out, Calls.entryAt (bs.length+1) bs 10 (arguments m xs) b n = .success out ∧
    Produced xs m out ∧ Promises p f (arguments m xs) out.memory.live.store out.value ∧
    Calls.Ensures p 10 (arguments m xs) b n out

theorem anyBudget (ok : inspect bs fuel = some (p,f,code)) (input : Allowed m xs)
    (b : Budget) (n : Nat) :
    Transcript (Calls.entryAt (bs.length+1) bs 10 (arguments m xs) b n)
      (Calls.enter (project p) 10 (arguments m xs) b n) ∧
    (Answer bs p f m xs b n ∨ ∃ site ticks,
      Calls.entryAt (bs.length+1) bs 10 (arguments m xs) b n = .rejected .limit site ticks) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
  obtain ⟨⟨p,rows⟩,done,f,index,code,body,_,⟨⟨orig,table⟩,big⟩,rfl,rfl,rfl⟩ := ok
  obtain ⟨good,pre⟩ := ready table big (capacityExact.mp input)
  have seen := verified done
  have both := Table.everyBudget (Calls.sureWithLend true) seen.generated seen.all
    (by decide) index body good pre b n Calls.noInput
  have read : decodeAt (bs.length+1) bs = some p := seen.read
  refine ⟨by rw [Calls.entryRead read]; exact both.transcript,?_⟩
  have fine := both.safe
  cases run : Calls.enter p 10 (arguments m xs) b n with
  | success out =>
    have retained := both.same.symm.trans run
    have long := restores seen (by decide) index retained
    have runtime := Calls.ensured run
    rw [run] at fine
    have value := (emitted table).mp (show Promises _ _ _ _ _ from fine)
    exact .inl ⟨out,by rw [Calls.entryRead read];exact run,returned orig index runtime long value,
      (emitted orig).mpr value,runtime⟩
  | rejected error site ticks =>
    rw [run] at fine
    change error = .limit at fine
    exact .inr ⟨site,ticks,by rw [Calls.entryRead read,run,fine]⟩

theorem total (ok : inspect bs fuel = some (p,f,code)) (input : Allowed m xs) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
      rank b (first 10 code) < n → Answer bs p f m xs b n :=
  (fromBytes ok (capacityExact.mp input)).2.2.2.2

#print axioms capacityExact
#print axioms anyBudget
#print axioms total
end Makoto.S1.Raw.Full.Goal.Erased.Currency
