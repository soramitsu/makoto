import DataErasedVarintPredicates

/-! Instantiate the caller on every legal field number and every
    machine payload. Only the first parameter occurs in the contract. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

def arguments (k : Nat) (v : UInt64) :=
  [Full.number k .U32,Full.number v.toNat .U64]

def entry (p : Program) (f : Func) :=
  decide (f.params.length = 2 ∧ f.ret = .Bool ∧ f.mayDiverge = false ∧
    (f.locals[0]?).map LocalDecl.ty = some (.Int .U32) ∧
    (f.locals[1]?).map LocalDecl.ty = some (.Int .U64)) &&
  (f.locals.all fun d => Goal.stored d.ty) &&
  decide (f.requires.map (fun c => render p (vars 2) true c.prop) = [some (number (x 0))]) &&
  f.ensures.any demandsYes && f.ensures.all demandsYes

variable {p : Program} {f : Func} {k : Nat} {v : UInt64}

theorem actualInputs {args : List Value} :
    Shows p (env (inputs args 0) (inputs args 1) .unit .unit) (vars 2)
      ⟨inputs args,inputs args,.unit,fun _ => .unit⟩ := by
  have atSlot : ∀ l t, (vars 2).cur[l]? = some (some t) →
      t.val p (env (inputs args 0) (inputs args 1) .unit .unit) = inputs args l := by
    intro l t eq
    match l with
    | 0 | 1 | _+2 => simp [vars] at eq <;> subst t <;> rfl
  exact ⟨atSlot,atSlot,by simp [vars],by simp [vars]⟩

theorem prepared (ok : entry p f = true) (valid : 1 ≤ k ∧ k ≤ 536870911) :
    Static.Admissible p f (arguments k v) ∧ Requires p f (arguments k v) := by
  simp only [entry,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨count,_,_,a,b⟩,flat⟩,rendered⟩,_⟩,_⟩ := ok
  constructor
  · refine ⟨count.symm,?_,?_,?_⟩
    · intro i w d at' found
      match i with
      | 0 =>
        simp [arguments] at at'
        rw [found] at a
        simp [← at',Option.some.inj a,Full.number,Full.fits,Data.inRange,Data.bits,Data.signed]
        omega
      | 1 =>
        simp [arguments] at at'
        rw [found] at b
        have bound := v.toNat_lt
        simp [← at',Option.some.inj b,Full.number,Full.fits,Data.inRange,Data.bits,Data.signed]
        omega
      | _+2 => simp [arguments] at at'
    · simp [arguments,Full.number,Value.live,Value.every,filled]
    · simp [arguments,Full.number,Value.owners,Kind.owns]
  · refine ⟨Within.flat flat,fun c mem => ?_⟩
    have seen := List.mem_map_of_mem (f := fun d : Clause => render p (vars 2) true d.prop) mem
    rw [rendered] at seen
    have req : (number (x 0)).holds p
        (env (inputs (arguments k v) 0) (inputs (arguments k v) 1) .unit .unit) ↔ _ :=
      renders c.prop (actualInputs (args := arguments k v)) (List.mem_singleton.mp seen)
    apply req.mp
    simp [number,x,env,inputs,arguments,Full.number,image,label,Image.num]
    omega

#print axioms prepared
end Makoto.S1.Raw.Full.Goal.Erased.Varint
