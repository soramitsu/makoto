import FrameVectorArgs

/-! Execute a statement in the active frame. Calls prepare the new
    frame, leaving the depth check to the outer loop. Returns keep
    pending arguments in the active frame until it is popped. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Output := Heap × File × Signal

def write (a : Allocator) (r : Roots) (h : Heap) (s : File) (pl : Place) (o : TOp) :
    Option Output := do
  let (h',t) ← assign a r h s pl o
  return (h',t,.next)

def store (h : Heap) (s : File) (d : Nat) (v : Value) : Option Output := do
  let _ ← s[d]?
  return (h,s.setIfInBounds d (.val v),.next)

def issue (a : Allocator) (p : Program) (r : Roots) (h : Heap) (s : File) :
    TStmt → Option Output
  | .letv d e => match e with
    | .use o => write a r h s ⟨d,none⟩ o
    | _ => do store h s d (← Raw.Events.primitive h s e)
  | .assign pl o => write a r h s pl o
  | .bounds d o pl => do
    let i ← Cursor.index (values h s) o
    let size ← Cursor.length (values h s) pl
    store h s d (← boundsValue i size)
  | .branch o yes no => do
    let b ← Cursor.flag (values h s) o
    return (h,s,.enter (if b then yes else no))
  | .loop head o body => some (h,s,.loop head o body)
  | .call d id args => do
    let f ← p id
    guard (args.length = f.signature.params.length)
    let b ← bindArgs a r ⟨h,s,[],[]⟩ 0 args
    guard (b.args.length ≤ f.locals.length)
    return (b.heap,b.slots,.call (Storage.Memory.enter f b.args (some ⟨d,b.writes⟩)))
  | .ret o => do return (h,s,.ret (← o.typed (peek h s)))

variable {a : Allocator} {p : Program} {r : Roots} {h h' : Heap} {s t : File}
    {stmt : TStmt} {sig : Signal} {pl : Place} {o : TOp}

private theorem written (ok : write a r h s pl o = some (h',t,sig)) :
    Assign r h s pl o h' t ∧ sig = .next := by
  simp only [write,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,made,eq⟩ := ok
  cases eq
  exact ⟨assigned made,rfl⟩

private theorem computed {e : TExpr} {d : Nat}
    (ok : (Raw.Events.primitive h s e).bind (store h s d) = some (h',t,sig)) :
    Issue Raw.Events.primitive p h s r (.letv d e) h' t sig := by
  obtain ⟨_,ran,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,dst,eq⟩ := Option.bind_eq_some_iff.mp done
  cases Option.some.inj eq
  exact .computed ran dst

theorem issued (ok : issue a p r h s stmt = some (h',t,sig)) :
    Issue Raw.Events.primitive p h s r stmt h' t sig := by
  cases stmt with
  | letv d e =>
    cases e with
    | use =>
      obtain ⟨made,rfl⟩ := written ok
      exact .copy made
    | _ => exact computed ok
  | assign =>
    obtain ⟨made,rfl⟩ := written ok
    exact .assign made
  | bounds =>
    simp only [issue,store,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,idx,_,len,_,valid,_,dst,eq⟩ := ok
    cases eq
    exact .bounds idx len valid dst
  | branch =>
    obtain ⟨_,tested,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact .branch tested
  | loop => cases Option.some.inj ok; exact .loop
  | call =>
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,target,_,arity,_,made,_,size,eq⟩ := ok
    cases eq
    exact .call target (by simpa [guard] using arity) (bound made) (by simpa [guard] using size)
  | ret =>
    obtain ⟨_,ran,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact .ret ran

run_cmd do
  checkNativeProofAxioms ``issued

end NativeProof.Frames.Vector
