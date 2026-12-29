import DataErasedVarintMinimal

/-! Discharge all five callees in the projected table. The field theorem
    has only the executable check and the public number bound as premises. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192
attribute [local instance] wire

def calleeRules (i : Nat) (g : Obligation) : List Rule :=
  let v := localSlot g
  match i with
  | 7 => Put.rules g
  | 8 => Decode.rules g
  | 23 => Encode.argumentRules v ++ Encode.postRules v
  | 30 => Scan.rules v
  | 31 => Fold.rules g
  | _ => []

def proves (i : Nat) (g : Obligation) :=
  (calleeRules i g).any fun r => r.val.applies g

def complete (rows : Table.Rows) :=
  rows.all fun item => !dependencies.contains item.1 || item.2.all (proves item.1)

def verify (bs : List UInt8) (fuel : Nat) : Option (Program × Func × Block × Table.Rows) := do
  let (p,f,code,_,rows) ← check bs fuel
  guard (complete rows)
  return (p,f,code,rows)

variable {p : Program} {i fuel : Nat} {g : Obligation} {rows : Table.Rows}
    {bs : List UInt8} {f : Func} {code : Block}

theorem proved (ok : proves i g = true) : g.Valid p := by
  obtain ⟨rule,_,hit⟩ := List.any_eq_true.mp ok
  exact Table.Shapes.Pattern.sound rule.property hit

theorem callees (ok : complete rows = true) : Remaining p rows := by
  intro item mem dep g inside
  have h := List.all_eq_true.mp ok item mem
  simp only [List.contains_iff_mem.mpr dep,Bool.not_true,Bool.false_or] at h
  exact proved (List.all_eq_true.mp h g inside)

theorem verified {k : Nat} {v : UInt64}
    (ok : verify bs fuel = some (p,f,code,rows)) (range : 1 ≤ k ∧ k ≤ 536870911) :
    Table.TrueEntry bs p f code 47 (arguments k v) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_,_,_,_⟩,checked,_,done,rfl,rfl,rfl,rfl⟩ := ok
  exact fromBytes checked (callees done) range

theorem closure (ok : verify bs fuel = some (p,f,code,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∀ i ∈ used, Equation p i) ∧
    Table.inspect Calls.sure (Table.retain p keep) level fuel = some rows ∧
    Table.All (project p) rows := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_,_,_,_⟩,checked,_,done,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨unique,_,_,defs,_⟩ := callerChecked checked
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at checked
  obtain ⟨⟨_,_,_⟩,_,_,_,_,_,_,inspect,_,all,rfl,rfl,rfl,rfl,rfl⟩ := checked
  exact ⟨unique,defs,inspect,allRows all (callees done)⟩

theorem member {g : Func} {body : Block} {args : List Value}
    (ok : verify bs fuel = some (p,f,code,rows)) (selected : keep i = true)
    (slot : p.fns[i]? = some g) (decl : g.body = some body) (finite : g.mayDiverge = false)
    (good : Static.Admissible p g args) (pre : Requires (project p) (Table.layout g) args) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
      rank b (first i body) < n →
        ∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
          Promises (project p) (Table.layout g) args out.memory.live.store out.value ∧
          Calls.Ensures p i args b n out := by
  obtain ⟨_,_,checked,valid⟩ := closure ok
  obtain ⟨d,t,ready⟩ := Table.totalTable Calls.sureLend checked valid
    (Table.selected slot selected) decl finite (Table.admissible good) pre Calls.noInput
  have read : decodeAt (bs.length+1) bs = some p := by
    simp only [verify,check,Erased.generate,exactRead,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    change decodeAll bs = some p
    grind only
  refine ⟨d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,run,post⟩ := ready b depth steps n rank'
  have done := Calls.Extend.enter (Table.retained p keep) run
  exact ⟨out,by rw [Calls.entryRead read];exact done,post,Calls.ensured done⟩

#print axioms proved
#print axioms callees
#print axioms verified
#print axioms closure
#print axioms member
end Makoto.S1.Raw.Full.Goal.Erased.Varint
