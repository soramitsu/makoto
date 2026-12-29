import DataErasedTableRows

/-! Return on the original, unprojected stack. For a selected table
    the source contracts are interpreted against that same proof table.
    Success restores every disabled slot and yields the runtime
    ownership and trace guarantee for the original program. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Program} {f : Func} {keep : Nat → Bool} {level : Nat → Nat}
    {bs : List UInt8} {i fuel n : Nat} {rows : Rows} {args : List Value} {code : Block}
    {input : Calls.Oracle} {rule : Calls.Rule} {b : Budget}

theorem generated (ok : generate bs keep level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    inspect Calls.values (retain p keep) level fuel = some rows := by
  simp only [generate,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,made,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,made⟩

theorem admissible (good : Static.Admissible p f args) :
    Static.Admissible (table (retain p keep)) (layout f) args := by
  refine ⟨good.count,fun i v d arg decl => ?_,good.live,good.distinct⟩
  rw [fitsEq,Calls.Extend.fitEq (retained p keep)]
  exact good.typed i v d arg decl

theorem tableIndex (index : p.fns[i]? = some f) :
    (table p).fns[i]? = some (layout f) := by rw [indexed,index];rfl

theorem tableBody (body : f.body = some code) :
    (layout f).body = some (code.map slotOf) := by simp [layout,body]

theorem actual {d z : Calls.Result} {out : Calls.Good}
    (link : Transcript d z) (ok : z = .success out) :
    ∃ v, d = .success v ∧ v.memory = out.memory ∧ v.value = out.value := by
  cases ok
  cases link
  exact ⟨_,rfl,rfl,rfl⟩

variable [Meaning]

theorem safeTable (law : Goal.Lawful rule) (ok : inspect rule p level fuel = some rows)
    (valid : All (table p) rows) (index : p.fns[i]? = some f)
    (body : f.body = some code) (good : Static.Admissible (table p) (layout f) args)
    (pre : Requires (table p) (layout f) args) :
    Ends (Promises (table p) (layout f) args) (Calls.enter p i args b n input) := by
  have done := safeCalls (b := b) (n := n) law (accepted ok) (coverage ok valid)
    (tableIndex index) (tableBody body) good pre input
  have link := entry p i args b n input
  generalize Calls.enter p i args b n input = d at link ⊢
  generalize Calls.enter (table p) i args b n input = z at done link
  cases link <;> exact done

theorem totalTable (law : Goal.Lawful rule) (ok : inspect rule p level fuel = some rows)
    (valid : All (table p) rows) (index : p.fns[i]? = some f)
    (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible (table p) (layout f) args) (pre : Requires (table p) (layout f) args)
    (input : Calls.Oracle) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
      rank b (first i code) < n →
      ∃ out, Calls.enter p i args b n input = .success out ∧
        Promises (table p) (layout f) args out.memory.live.store out.value := by
  obtain ⟨d,t,ready⟩ := totalStack law (accepted ok) (coverage ok valid) (layers ok)
    (tableIndex index) (tableBody body) finite good pre input
  refine ⟨d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,ran,post⟩ := ready b depth steps n ((ranked (initial i code) b) ▸ rank')
  obtain ⟨v,done,mem,val⟩ := actual (entry p i args b n input) ran
  exact ⟨v,done,by rw [mem,val]; exact post⟩

theorem fromBytes (ok : generate bs keep level fuel = some (p,rows))
    (valid : All (table (retain p keep)) rows) (enabled : keep i = true)
    (index : p.fns[i]? = some f) (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args)
    (pre : Requires (table (retain p keep)) (layout f) args) (input : Calls.Oracle) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
      rank b (first i code) < n →
      ∃ out, Calls.enter p i args b n input = .success out ∧
        Promises (table (retain p keep)) (layout f) args out.memory.live.store out.value ∧
        Calls.Ensures p i args b n out input := by
  obtain ⟨unique,check⟩ := generated ok
  obtain ⟨d,t,ready⟩ := totalTable Calls.valuesLend check valid (selected index enabled) body
    finite (admissible good) pre input
  refine ⟨unique,d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,ran,post⟩ := ready b depth steps n rank'
  have done := Calls.Extend.enter (retained p keep) ran
  exact ⟨out,done,post,Calls.ensured done⟩

#print axioms generated
#print axioms safeTable
#print axioms totalTable
#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
