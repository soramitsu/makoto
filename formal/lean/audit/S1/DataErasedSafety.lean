import DataErasedOriginal
import DataErasedLimits

/-! Safety at every budget. A selected body may diverge. Its
    executions either return a contract-preserving value or reach
    a resource limit at the same site and tick as the proof table. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {bs : List UInt8} {rows : Rows} {level : Nat → Nat}
    {keep : Nat → Bool} {fuel i : Nat} {args : List Value} {f : Func} {code : Block}

/-- The final value and ownership information are for the original
    program. A refusal agrees with the static ghost projection. -/
theorem originalSafe {rule : Calls.Rule} (law : Goal.Lawful rule)
    (ok : inspect rule (retain p keep) level fuel = some rows)
    (version : wide p = wide (table (retain p keep))) (valid : All p rows)
    (chosen : keep i = true) (index : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (b : Budget) (n : Nat) (input : Calls.Oracle) :
    (∃ out, Calls.enter p i args b n input = .success out ∧
      Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out input) ∨
    ∃ site tick, Calls.enter p i args b n input = .rejected .limit site tick ∧
      Calls.enter (table (retain p keep)) i args b n input = .rejected .limit site tick := by
  have h : Compatible p (table (retain p keep)) := ⟨rfl,version⟩
  have done := safeTable (b := b) (n := n) (input := input) law ok ((h.all rows).mp valid)
    (selected index chosen) body (admissible good) ((h.pre f args).mp pre)
  cases run : Calls.enter (retain p keep) i args b n input with
  | success out =>
    rw [run] at done
    have actual := Calls.Extend.enter (retained p keep) run
    exact .inl ⟨out,actual,(h.post f args _ _).mpr done,Calls.ensured actual⟩
  | rejected why site tick =>
    rw [run] at done
    have limited : why = .limit := done
    subst why
    refine .inr ⟨site,tick,Calls.Extend.Erased.enterLimit (retained p keep) run,?_⟩
    have same := entry (retain p keep) i args b n input
    rw [run] at same
    generalize Calls.enter (table (retain p keep)) i args b n input = r at same ⊢
    cases same
    rfl

theorem safeVerified (ok : verifyEntries bs keep level fuel = some (p,rows))
    (chosen : keep i = true) (index : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args) (b : Budget) (n : Nat) :
    (∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
      Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out) ∨
    ∃ site tick, Calls.entryAt (bs.length+1) bs i args b n = .rejected .limit site tick ∧
      Calls.enter (table (retain p keep)) i args b n = .rejected .limit site tick := by
  have valid := (originalVerified ok).2.1
  simp only [verifyEntries,assemble,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,⟨_,read,_,ran,rfl,rfl⟩,_,same,_,_,rfl,rfl⟩ := ok
  rw [Calls.entryRead read]
  exact originalSafe (Calls.sureWithLend true) ran same valid chosen index body good pre b n Calls.noInput

#print axioms originalSafe
#print axioms safeVerified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
