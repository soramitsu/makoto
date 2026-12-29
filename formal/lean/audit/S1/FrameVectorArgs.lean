import FrameVectorSlots

/-! Move mutable roots out of the caller. Append each argument and
    pending writeback before acquiring the next one. Shared slots
    in the prefix remain protected until the call is handed off. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def assign (a : Allocator) (r : Roots) (h : Heap) (s : File) (pl : Place)
    (o : TOp) : Option (Heap × File) := do
  match pl.index with
  | none =>
    let (h',src,y) ← operand a r h s o
    let _ ← src[pl.var]?
    return (h',src.setIfInBounds pl.var y)
  | some j =>
    let .number _ n ← o.typed (peek h s) | none
    let .number _ i ← peek h s j | none
    let x ← s[pl.var]?
    let .words xs ← x.contents h | none
    guard (i < xs.length)
    let (h',y) ← modify a r h s (.words (xs.set i n)) x
    return (h',s.setIfInBounds pl.var y)

variable {a : Allocator} {r : Roots} {h h' : Heap} {s t : File} {pl : Place} {o : TOp}

theorem assigned (ok : assign a r h s pl o = some (h',t)) :
    Assign r h s pl o h' t := by
  rcases pl with ⟨d,_|j⟩
  · simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨⟨_,_,_⟩,source,_,dst,eq⟩ := ok
    cases eq
    exact .whole (readSlot source) dst
  · simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,rhs,rest⟩ := ok
    cases v with
    | number ty n =>
      obtain ⟨u,index,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases u with
      | number tag i =>
        obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨z,array,rest⟩ := Option.bind_eq_some_iff.mp rest
        cases z with
        | words xs =>
          obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨⟨_,_⟩,changed,eq⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj eq
          exact .indexed rhs index hit array (by simpa [guard] using valid) (modified hit changed)
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest

def acquire (a : Allocator) (r : Roots) (h : Heap) (s : File) :
    TArg → Option (Heap × File × Slot)
  | .value o => operand a r h s o
  | .shared i => operand a r h s (.copy i)
  | .mutable i => do
    let x ← s[i]?
    let _ ← x.contents h
    return (h,s.setIfInBounds i .uninit,x)

theorem acquired {arg : TArg} {y : Slot} (ok : acquire a r h s arg = some (h',t,y)) :
    Acquire r h s arg h' t y := by
  cases arg with
  | value => exact .value (readSlot ok)
  | shared => exact .shared (readSlot ok)
  | mutable =>
    simp only [acquire,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,_,live,eq⟩ := ok
    cases eq
    exact .mutable hit live

structure Binding where
  heap : Heap
  slots : File
  args : List Slot
  writes : Cursor.Roots

def bindArgs (a : Allocator) (r : Roots) (b : Binding) (k : Nat) :
    List TArg → Option Binding
  | [] => some b
  | arg::args => do
    let (h,s,x) ← acquire a r b.heap b.slots arg
    bindArgs a (r.save x) ⟨h,s,b.args ++ [x],b.writes ++ Cursor.record k arg []⟩ (k+1) args

theorem accumulated {args : List TArg} {b out : Binding} {k : Nat}
    (ok : bindArgs a r b k args = some out) :
    ∃ xs writes, Bind r b.heap b.slots k args out.heap out.slots xs writes ∧
      out.args = b.args ++ xs ∧ out.writes = b.writes ++ writes := by
  induction args generalizing r b k with
  | nil =>
    cases Option.some.inj ok
    exact ⟨[],[],.nil,by simp,by simp⟩
  | cons arg args ih =>
    simp only [bindArgs,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_,_⟩,made,rest⟩ := ok
    obtain ⟨_,_,later,params,writes⟩ := ih rest
    refine ⟨_,_,.cons (acquired made) later,?_,?_⟩
    · simpa using params
    cases arg <;> simpa [Cursor.record] using writes

theorem bound {args : List TArg} {out : Binding}
    (ok : bindArgs a r ⟨h,s,[],[]⟩ 0 args = some out) :
    Bind r h s 0 args out.heap out.slots out.args out.writes := by
  obtain ⟨_,_,made,same,roots⟩ := accumulated ok
  rw [same,roots]
  exact made

run_cmd do
  checkNativeProofAxioms ``assigned
  checkNativeProofAxioms ``acquired
  checkNativeProofAxioms ``bound

end NativeProof.Frames.Vector
