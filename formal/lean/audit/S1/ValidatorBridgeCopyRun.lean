import ValidatorBridgeCopyStatic
import DataCallNative

/-! A copied local, projected load, repeated element or source slice
    can carry neither storage identities nor any linear record. The
    formation check is required for the latter conclusion. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Copy
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Program} {t u : Ty} {n m i j fuel : Nat} {ids : List Nat}
open Raw.Full Raw.Full.Static

variable {f g : Func} {st z : St} {s : Store} {q : Place} {v : Value}

structure Duplicable (p : Program) (t : Ty) (v : Value) : Prop where
  typed : Has p false t v
  copy : Copy.check p t = true
  nonlinear : Linearity.check p t = false
  clear : v.every (unmarked p) = true
  free : v.owners = []

theorem duplicable (table : formed p = true) (ok : copies p t = true)
    (good : Has p false t v) : Duplicable p t v := by
  have yes := admitted ok
  have no := disjoint table yes
  have none : ¬Linear p t := by rw [← Linearity.check_iff,no]; simp
  exact ⟨good,yes,no,Linearity.clear good none,freeOwners ok good⟩

theorem localCopy (table : formed p = true) (model : Models p f st s)
    (ok : operand p f st (.Copy i) = some (t,z)) :
    z = st ∧ ∃ v, readOperand s (.Copy i) = some (v,s) ∧ Duplicable p t v := by
  simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,decl,_,⟨safe,copy⟩,rfl,rfl⟩ := ok
  obtain ⟨x,_,read,good⟩ := fromRoot model decl safe
  have clean := duplicable table copy good
  exact ⟨rfl,x,by simp [readOperand,read,clean.free,guard],clean⟩

theorem projected (table : formed p = true) (model : Models p f st s)
    (ok : rvalue p f st t (.Load q) = some z) :
    z = st ∧ ∃ root path x, locate s q = some (root,path,x) ∧
      compute s (.Load q) = .ok (x,s) ∧ Duplicable p t x := by
  simp only [rvalue,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,types,_,⟨safe,copy,rfl⟩,rfl⟩ := ok
  obtain ⟨root,_,path,x,_,_,_,found,_,good,_⟩ := complete' model types safe
  have clean := duplicable table copy good
  refine ⟨rfl,root,path,x,found,?_,clean⟩
  simp [compute,loaded found (hasLive good),clean.free,must,require,Bind.bind,Except.bind]; rfl

/-- Zero repetitions discard the original. One repetition moves it and
    does not require Copy. -/
theorem repeatMany {o : Operand} (table : formed p = true) (model : Models p f st s)
    (ok : rvalue p f st (.Array t n) (.Repeat o n) = some z) (many : n ≠ 1) :
    ∃ x r, readOperand s o = some (x,r) ∧ Duplicable p t x ∧
      compute s (.Repeat o n) = .ok (.node .array (List.replicate n x),r) ∧ Models p f z r := by
  simp only [rvalue,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,_,first,_,⟨eq,few⟩,rfl⟩ := ok
  cases eq
  obtain ⟨x,r,read,good,after⟩ := operandOk model first
  have clean := duplicable table (few.resolve_left many) good
  refine ⟨x,r,read,clean,?_,after⟩
  simp [compute,read,clean.free,must,require,Bind.bind,Except.bind]; rfl

theorem extend {xs ys : List Value} {id : Option Nat} {cap : Nat}
    (table : formed p = true) (ok : Calls.native p g = true)
    (op : Calls.opOf g = some .VecExtendFromSlice)
    (types : g.locals.map (·.ty) = [.Vec t,.Slice t])
    (typed : Has p false (.Slice t) (.node .array ys)) (room : xs.length + ys.length ≤ cap) :
    (∀ y ∈ ys, Duplicable p t y) ∧
    Calls.operate .VecExtendFromSlice [.node (.vec id cap) xs,.node .array ys] =
      some ([.node (.vec id cap) (xs ++ ys),.node .array ys],[],unit) := by
  obtain ⟨_,_,tag,_,_,profile,_,copy⟩ := Calls.nativeParts ok
  rw [op] at tag
  cases tag
  simp only [Calls.profile,types,Option.some.injEq,Prod.mk.injEq,List.cons.injEq,Ty.Vec.injEq] at profile
  obtain ⟨_,⟨eq,_⟩,_⟩ := profile
  cases eq
  cases typed with
  | slice _ all =>
    have clean := fun y inside => duplicable table (copy rfl) (all y inside)
    have none : ys.flatMap Value.owners = [] :=
      List.flatMap_eq_nil_iff.mpr fun y inside => (clean y inside).free
    exact ⟨clean,by simp [Calls.operate,room,none]⟩

#print axioms localCopy
#print axioms projected
#print axioms repeatMany
#print axioms extend
end Makoto.S1.ValidatorBridge.Linearity.Copy
