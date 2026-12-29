import FrameVectorIssue

/-! Execute one outer pass in vector order. Both vectors keep their
    current item last. Block completion pops a continuation without
    ticking. An instruction first advances its program counter, then
    charges one tick, issues the statement and handles its signal. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def process (a : Allocator) (p : Program) (h : Heap) (n : Nat) (s : File)
    (k : List Cursor.Cursor) (l : Cursor.Link) (rest : List Storage.Memory.Frame) :
    Cursor.Cursor → Option World
  | .block stmts pc => do
    if pc = stmts.length then return Events.active h n s k l rest
    let stmt ← stmts[pc]?
    let next := k ++ [.block stmts (pc+1)]
    let m ← RuntimeEntry.step n maxSteps
    let (h',t,sig) ← issue a p ⟨stack rest,[]⟩ h s stmt
    return ⟨h',← handle h' m t next l rest sig⟩
  | .loop head cond body .top => do
    let m ← RuntimeEntry.step n maxSteps
    let next := k ++ [.loop head cond body .head]
    return ⟨h,← handle h m s next l rest (.enter head)⟩
  | .loop head cond body .head => do
    if ← Cursor.flag (values h s) cond then
      let next := k ++ [.loop head cond body .body]
      return ⟨h,← handle h n s next l rest (.enter body)⟩
    else return Events.active h n s k l rest
  | .loop head cond body .body =>
    some (Events.active h n s (k ++ [.loop head cond body .top]) l rest)

def next (a : Allocator) (p : Program) : World → Option World
  | ⟨h,.active n frames⟩ => do
    let fr ← frames.getLast?
    let c ← fr.conts.getLast?
    process a p h n fr.slots fr.conts.dropLast fr.link frames.dropLast c
  | _ => none

variable {a : Allocator} {p : Program} {h : Heap} {n : Nat} {s : File}
    {k : List Cursor.Cursor} {l : Cursor.Link} {rest : List Storage.Memory.Frame}
    {c : Cursor.Cursor} {x y : World}

theorem current (ok : process a p h n s k l rest c = some y) :
    Pass Raw.Events.primitive p (Events.active h n s (k ++ [c]) l rest) y := by
  cases c with
  | block stmts pc =>
    by_cases last : pc = stmts.length
    · subst pc
      simp [process] at ok
      subst y
      exact .block
    simp only [process,if_neg last,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,_,hit,_,charged,⟨_,_,_⟩,made,_,handled,rfl⟩ := ok
    exact .instruction hit charged (issued made) handled
  | loop head cond body phase =>
    cases phase with
    | top =>
      simp only [process,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,charged,_,handled,rfl⟩ := ok
      exact .top charged handled
    | head =>
      obtain ⟨b,test,rest⟩ := Option.bind_eq_some_iff.mp ok
      cases b with
      | false => cases Option.some.inj rest; exact .leave test
      | true =>
        simp only [if_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at rest
        obtain ⟨_,handled,eq⟩ := rest
        cases Option.some.inj eq
        exact .again test handled
    | body => cases Option.some.inj ok; exact .body

theorem advanced (ok : next a p x = some y) :
    Pass Raw.Events.primitive p x y := by
  rcases x with ⟨h,st⟩
  cases st with
  | returned => cases ok
  | active n frames =>
    simp only [next,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨s,conts,l⟩,frame,c,cursor,done⟩ := ok
    obtain ⟨rest,rfl⟩ := List.getLast?_eq_some_iff.mp frame
    obtain ⟨k,rfl⟩ := List.getLast?_eq_some_iff.mp cursor
    simp only [List.dropLast_concat] at done
    exact current done

run_cmd do
  checkNativeProofAxioms ``current
  checkNativeProofAxioms ``advanced

end NativeProof.Frames.Vector
