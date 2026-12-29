import DataErasedRound
import DataErasedEquations

/-! Regenerate all rows of the selected call closure. The two auxiliary
    specification meanings are confined to the validation proof. The
    result on the original bytes holds for every meaning. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def suite (v : Nat → Term) : List Checked :=
  [encoder v,decoder v,recovered v,narrowed v] ++ narrowing v ++ widening v ++
  parity v ++ residue v

def admits (g : Obligation) : Bool :=
  decideGoal g || bounds g || (suite (slot g)).any (fun q => q.val.applies g)

def complete (rows : Rows) := rows.all fun item => item.2.all admits

def verify (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel i : Nat) (ty : IntTy) :
    Option (Program × Func × Block) := do
  let (p,f,code,rows) ← candidate bs keep level fuel i ty
  guard (definitions p && complete rows)
  return (p,f,code)

variable {p : Program} {f : Func} {keep : Nat → Bool} {level : Nat → Nat}
    {bs : List UInt8} {i fuel : Nat} {rows : Rows} {code : Block} {ty : IntTy} {x : Int}

theorem sound {g : Obligation} (ok : admits g = true) : @Obligation.Valid words p g := by
  rcases (Bool.or_eq_true _ _).mp ok with eq|rule
  · rcases (Bool.or_eq_true _ _).mp eq with easy|arith
    · exact @decided words p g easy
    exact bounded arith
  exact checked rule

theorem allRows (ok : complete rows = true) : @All words p rows := by
  intro item member g inside
  exact sound (List.all_eq_true.mp (List.all_eq_true.mp ok _ member) g inside)

variable [Meaning]

theorem independent {args : List Value} (shape : accepts f ty = true)
    (proof : @TrueEntry words bs p f code i args) : TrueEntry bs p f code i args := by
  simp only [accepts,Bool.and_eq_true] at shape
  obtain ⟨valid,slot,body,d,t,run⟩ := proof
  refine ⟨valid,slot,body,d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,done,value,post,good⟩ := run b depth steps n rank'
  refine ⟨out,done,value,?_,good⟩
  rintro ⟨⟨k,ty,sp⟩,orig,decl⟩ mem
  have claim := List.all_eq_true.mp shape.2 _ mem
  have kind : k = .Result := by
    cases k <;> first | rfl | contradiction
  subst k
  exact post _ mem

theorem verified (ok : verify bs keep level fuel i ty = some (p,f,code))
    (range : Data.inRange ty x = true) :
    Equation p 14 ∧ Equation p 15 ∧ TrueEntry bs p f code i [number x ty] := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,code,rows⟩,made,_,valid,rfl,rfl,rfl⟩ := ok
  obtain ⟨facts,goals⟩ := Bool.and_eq_true _ _ |>.mp valid
  obtain ⟨first,second⟩ := equations (p := p) facts
  refine ⟨first,second,?_⟩
  have proof : @TrueEntry words bs p f code i [number x ty] := by
    letI := words
    exact returnsTrue made (allRows goals) range
  simp only [candidate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨⟨_,_⟩,_,_,_,_,_,_,_,_,shape,rfl,rfl,rfl,rfl⟩ := made
  exact independent shape proof

#print axioms sound
#print axioms allRows
#print axioms independent
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
