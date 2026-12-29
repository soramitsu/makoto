import FrameHeapRealization
import FrameHeapDriver

/-! Every tagged binding and successful statement lifts to a concrete
    address transition. The earlier arguments and all suspended callers
    are protected regardless of the address choices for later operands. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {h : Heap} {s : File} {z : Live} {t u : Locals} {a : TArg}
    {i : Nat} {args : List TArg} {result : Binding}

theorem acquireExists (ok : acquire (cells h s) a = some (z,t)) (r : Roots) :
    ∃ h' u y, Acquire r h s a h' u y ∧ cells h' u = t := by
  cases a with
  | value o =>
    obtain ⟨_,_,_,used,same⟩ := canUse (o := o) ok r
    exact ⟨_,_,_,.value used,same⟩
  | shared i =>
    obtain ⟨_,_,_,used,same⟩ := canUse (o := .copy i) ok r
    exact ⟨_,_,_,.shared used,same⟩
  | mutable i =>
    change take (cells h s) i = some (z,t) at ok
    simp only [take,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨old,fetched,rfl,rfl⟩ := ok
    obtain ⟨_,hit,live⟩ := present fetched
    refine ⟨_,_,_,.mutable hit (v := old.value) ?_,?_⟩
    · rw [← slotValue,live]
      rfl
    simp [cells,Slot.read]

theorem bindExists (ok : Storage.bind (cells h s) i args = some result) (r : Roots) :
    ∃ h' u xs writes, Bind r h s i args h' u xs writes := by
  induction args generalizing h s i r result with
  | nil => exact ⟨_,_,_,_,.nil⟩
  | cons arg args ih =>
    simp only [Storage.bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,head,rest,later,_⟩ := ok
    obtain ⟨h',u,y,first,same⟩ := acquireExists head r
    simp only [← same] at later
    obtain ⟨_,_,_,_,tail⟩ := ih later (r.save y)
    exact ⟨_,_,_,_,.cons first tail⟩

variable {p : Program} {n d : Nat} {k : List Cursor.Cursor} {l : Cursor.Link}
    {r : Roots} {f : TypedFn} {e : TExpr} {b : TStmt} {y : Machine}

private theorem destination (ok : store (cells h s) d z = some t) :
    ∃ old, s[d]? = some old := by
  have fits : d < s.size := by
    apply Classical.byContradiction
    intro bad
    simp [store,cells,bad] at ok
  exact ⟨_,Array.getElem?_eq_getElem fits⟩

private theorem computeExists (ok : rvalue (cells h s) e = some (z,t))
    (put : store t d z = some u) (r : Roots) :
    ∃ h' out, Execute p h n s k l r (.letv d e) h' out := by
  cases e with
  | use o =>
    have copied : assign (cells h s) ⟨d,none⟩ o = some u := by
      change operand (cells h s) o = some (z,t) at ok
      simp [assign,ok,put]
    obtain ⟨_,_,done,_⟩ := (realize r).mp copied
    exact ⟨_,_,.copy done⟩
  | _ =>
    simp only [rvalue,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨v,hit,rfl,rfl⟩ := ok
    obtain ⟨_,dst⟩ := destination put
    refine ⟨_,_,.computed (v := v.val) ?_ dst⟩
    simp only [evaluate]
    rw [← valuesRead,hit]
    rfl

theorem dispatchExists (ok : Storage.statement p n (cells h s) k l (r.stack.map (Frame.read h)) b =
    some y) : ∃ h' out, Execute p h n s k l r b h' out := by
  cases b with
  | letv d e =>
    simp only [Storage.statement,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,eval,_,put,_⟩ := ok
    exact computeExists eval put r
  | assign pl o =>
    obtain ⟨_,made,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,done,_⟩ := (realize r).mp made
    exact ⟨_,_,.assign done⟩
  | bounds d o pl =>
    simp only [Storage.statement,bounds,Option.bind_eq_bind,Option.bind_eq_some_iff,valuesRead] at ok
    obtain ⟨_,index,_,length,_,⟨_,valid,set⟩,_⟩ := ok
    obtain ⟨_,dst⟩ := destination set
    exact ⟨_,_,.bounds index length valid dst⟩
  | branch o yes no =>
    simp only [Storage.statement,Option.bind_eq_bind,Option.bind_eq_some_iff,valuesRead] at ok
    obtain ⟨_,tested,_⟩ := ok
    exact ⟨_,_,.branch tested⟩
  | loop => exact ⟨_,_,.loop⟩
  | call d id args =>
    simp only [Storage.statement,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨f,target,_,arity,built,prepared,_,size,_,space,_⟩ := ok
    obtain ⟨_,_,_,_,made⟩ := bindExists prepared r
    obtain ⟨_,ls,live,done⟩ := bindSlots made
    cases Option.some.inj (done.symm.trans prepared)
    have len := congrArg List.length live
    simp [guard] at arity size space
    simp at len
    exact ⟨_,_,.call target arity made (len ▸ size) space⟩
  | ret o =>
    rw [ret] at ok
    obtain ⟨_,ran,_⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,got,done⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨_,_,.ret got done⟩

run_cmd do
  checkNativeProofAxioms ``bindExists
  checkNativeProofAxioms ``dispatchExists

end NativeProof.Frames.Storage.Memory
