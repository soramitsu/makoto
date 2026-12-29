import ValidatorBridgeLinearityValues
import DataCallNative
import HeapRecords

/-! The admissibility premise for the four intrinsic families that
    can discard a value. Recover the type argument from the declaration
    before the test. This does not check the separate name, effect,
    contract or well-formedness requirements of E0925. -/
namespace Makoto.S1.ValidatorBridge.Linearity
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Raw.Full

def payload (g : Func) : Option Ty :=
  let ms : List ParamMode := g.params.map (·.mode)
  let ts : List Ty := g.locals.map (·.ty)
  match g.body,g.intrinsic,ms,ts,g.ret with
  | none,some (.Heap .VecTruncate),[.RefMut,.Value],[.Vec t,.Int .Usize],.Unit => some t
  | none,some (.Heap .BoxTryNew),[.Value],[t],.Option (.Box u)
  | none,some (.Heap .SharedTryNew),[.Value],[t],.Option (.Shared u) =>
    if t = u then some t else none
  | none,some (.Sync .TaskDetach),[.Value],[.Task t],.Unit => some t
  | _,_,_,_,_ => none

def admits (p : Program) (g : Func) : Bool :=
  (payload g).any fun t => !check p t

variable {p : Program} {g : Func} {t : Ty} {s : String} {h : Bool} {v : Value}

theorem admits_iff (shape : payload g = some t) : admits p g = true ↔ ¬Linear p t := by
  simp [admits,shape,← check_iff]

theorem discarded (shape : payload g = some t) (ok : admits p g = true)
    (typed : Static.Has p h t v) : v.every (unmarked p) = true :=
  clear typed ((admits_iff shape).mp ok)

theorem box (decl : Heap.Contracts.record t s .BoxTryNew = some g) :
    payload g = some t ∧ (admits p g = true ↔ ¬Linear p t) := by
  have shape : payload g = some t := by
    cases decl
    change (if t = t then some t else none) = some t
    simp
  exact ⟨shape,admits_iff shape⟩

theorem shared (decl : Heap.Contracts.record t s .SharedTryNew = some g) :
    payload g = some t ∧ (admits p g = true ↔ ¬Linear p t) := by
  have shape : payload g = some t := by
    cases decl
    change (if t = t then some t else none) = some t
    simp
  exact ⟨shape,admits_iff shape⟩

theorem detach (body : g.body = none) (tag : g.intrinsic = some (.Sync .TaskDetach))
    (arg : g.locals.map (·.ty) = [.Task t]) (mode : g.params.map (·.mode) = [.Value])
    (result : g.ret = .Unit) : payload g = some t ∧ (admits p g = true ↔ ¬Linear p t) := by
  have shape : payload g = some t := by simp [payload,body,tag,arg,mode,result]
  exact ⟨shape,admits_iff shape⟩

theorem vecBound (ok : Calls.declared p g = true) (slot : Ty.Vec t ∈ g.locals.map (·.ty)) :
    Static.bounded p 63 t = true := by
  obtain ⟨d,mem,eq⟩ := List.mem_map.mp slot
  obtain ⟨k,idx⟩ := List.mem_iff_getElem?.mp mem
  have small := (Calls.declaredParts ok).2.1.1 k d idx
  rcases Bool.or_eq_true_iff.mp small with plain|ghost
  · rw [eq] at plain
    exact plain
  · simp [ghostSlot,eq] at ghost

theorem truncate (ok : Calls.native p g = true) (op : Calls.opOf g = some .VecTruncate) :
    ∃ t, payload g = some t ∧ g.locals.map (·.ty) = [.Vec t,.Int .Usize] ∧
      admits p g = true ∧ ¬Linear p t := by
  have body := Calls.opBody op
  have tag : g.intrinsic = some (.Heap .VecTruncate) := by
    unfold Calls.opOf at op
    split at op <;> try contradiction
    cases op
    assumption
  simp only [Calls.native,op,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    Bool.not_eq_eq_eq_not,Bool.not_true] at ok
  obtain ⟨⟨decl,_⟩,t,_,⟨profile,_⟩,no⟩ := ok
  simp only [Calls.profile,Option.some.injEq,Prod.mk.injEq] at profile
  obtain ⟨mode,types,ret⟩ := profile
  have shape : payload g = some t := by simp [payload,body,tag,← mode,← types,← ret]
  have small := vecBound (t := t) decl (by rw [← types]; simp)
  have free : ¬Linear p t := by
    intro yes
    have enough := staticComplete 1 small yes
    exact Bool.false_ne_true (no.symm.trans enough)
  exact ⟨t,shape,types.symm,(admits_iff shape).mpr free,free⟩

/-- Recover the vector element type from a checked truncation record,
    then account for every owner and exclude linear values from the
    suffix removed by the actual Raw heap operation. -/
theorem suffix {id : Option Nat} {capacity j : Nat} {xs : List Value} {k : Value}
    (ok : Calls.native p g = true) (op : Calls.opOf g = some .VecTruncate)
    (arg : g.locals.map (·.ty) = [.Vec t,.Int .Usize])
    (typed : Static.Has p false (.Vec t) (.node (.vec id capacity) xs))
    (size : Calls.word k = some j) :
    admits p g = true ∧
    Calls.operate .VecTruncate [.node (.vec id capacity) xs,k] =
      some ([.node (.vec id capacity) (xs.take j),k],(xs.drop j).flatMap Value.owners,unit) ∧
    ∀ x ∈ xs.drop j, x.every (unmarked p) = true := by
  obtain ⟨u,shape,actual,yes,_⟩ := truncate ok op
  rw [arg] at actual
  cases actual
  refine ⟨yes,?_,?_⟩
  · simp only [Calls.operate,size,Option.bind_eq_bind,Option.bind_some]; rfl
  · cases typed with
    | vec _ all =>
      exact fun x atX => discarded shape yes (all _ (List.mem_of_mem_drop atX))

#print axioms suffix
#print axioms discarded
#print axioms box
#print axioms shared
#print axioms detach
#print axioms truncate
end Makoto.S1.ValidatorBridge.Linearity
