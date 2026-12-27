import DataSubsetCheck
import DataSpecExtend
import DataBytes
import DataLawRoutes

/-! Conditional total correctness for any checked collection of original
    functions. No obligations or static acceptance are assumed for the
    remaining bodies. The final execution is in the unmodified program. -/
namespace Makoto.S1.Raw.Full.Goal.Subset
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {keep : Nat → Bool} {i : Nat} {f : Func}
  {args : List Value} {code : Block}

theorem admissible (good : Static.Admissible p f args) :
    Static.Admissible (program p keep) f args := by
  refine ⟨good.count,?_,good.live,good.distinct⟩
  rw [Calls.Extend.fitEq (extension p keep)]
  exact good.typed

variable [Meaning]

def AllGoals (p : Program) (keep : Nat → Bool) : Prop :=
  ∀ i, keep i = true → ∀ f gs, p.fns[i]? = some f → f.body.isSome = true →
    goals p f = some gs → ∀ g ∈ gs, g.Valid p

/-- Success of the check guarantees that goal generation did not fail. -/
theorem settled (ok : check p keep = true) (proofs : AllGoals p keep) :
    Settled (program p keep) := by
  intro j g atSlot active
  obtain ⟨idx,present⟩ := original atSlot active
  obtain ⟨gs,full,part⟩ := same ok atSlot active
  refine ⟨gs,part,?_⟩
  intro t member
  exact (Obligation.withTypes (p := p) (q := program p keep) rfl t).mp
    (proofs j present g gs idx active full t member)

def Correct (p : Program) (keep : Nat → Bool) : Prop :=
  ∀ i, keep i = true → ∀ f code, p.fns[i]? = some f → f.body = some code → f.mayDiverge = false →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
        ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
          ∃ out, Calls.enter p i args b fuel input = .success out ∧
            Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b fuel out input

theorem correct (ok : check p keep = true) (proofs : AllGoals p keep) : Correct p keep := by
  intro j yes g body slot code finite vs good pre stream
  have valid := settled ok proofs
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨layout,accepted⟩,levels⟩,_⟩ := ok
  have requirements := (Requires.withLayout (p := p) (q := program p keep) rfl layout g vs).mp pre
  obtain ⟨d,t,runs⟩ := totalStack handedLend accepted valid (layeredSound levels)
    (kept slot yes) code finite (admissible good) requirements stream
  refine ⟨d,t,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,success,post⟩ := runs b deep long fuel enough
  have result := Calls.Extend.enter (extension p keep) success
  exact ⟨out,result,(Promises.withLayout (p := p) (q := program p keep) rfl layout g vs _ _).mpr post,Calls.ensured result⟩

theorem fromBytes {bs : List UInt8} (read : decodeAll bs = some p) (ok : check p keep = true) :
    (∀ q, Represents bs q ↔ q = p) ∧ (AllGoals p keep → Correct p keep) :=
  ⟨uniqueAt read,correct ok⟩

omit [Meaning] in
theorem modeled {bs : List UInt8} {level : Nat → Nat} (read : decodeAll bs = some p)
    (ok : check p keep = true) (model : Laws.modeled p level = true) :
    (∀ q, Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ [m : Meaning], Follows p m → AllGoals p keep → Correct p keep :=
  ⟨uniqueAt read,Laws.existsMeaning model,fun _ => correct ok⟩

#print axioms modeled
#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.Subset
