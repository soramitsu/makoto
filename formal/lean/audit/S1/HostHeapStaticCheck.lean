import HostHeapStaticCall

/-! A decidable edge check for a direct call to an allocating helper.
    The original positions and spans of the two child instructions are
    retained. The caller's next abstract store is the usual loan result. -/
namespace Makoto.S1.HostReserve.StaticBox
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f g : Func} {k : StmtKind} {st u : Static.St}
    {code : Block}

/-- Check the fallible box and the following return, including both
    shared-view and mutable-root guards. -/
def tail (p : Schema.Program) (g : Func) (st : Static.St) : Block → Bool
  | [⟨k,_,_⟩,⟨.Return arg,_,_⟩] =>
    match BoxOracle.select k with
    | none => false
    | some (l,i,o) =>
      Calls.gentle g k && Calls.gentle g (.Return arg) &&
      match BoxOracle.check p g st l i o with
      | none => false
      | some z => (StaticFlow.action p g (fun _ => false) (.Return arg) z).isSome
  | _ => false

theorem tailChecked (ok : tail p g st code = true) :
    ∃ l i o first sp arg last ep z done,
      code = [⟨call l i o,first,sp⟩,⟨.Return arg,last,ep⟩] ∧
      Calls.gentle g (call l i o) = true ∧
      BoxOracle.check p g st l i o = some z ∧
      Calls.gentle g (.Return arg) = true ∧
      StaticFlow.action p g (fun _ => false) (.Return arg) z = some done := by
  unfold tail at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i l i o selected
  unfold BoxOracle.select at selected
  split at selected <;> try contradiction
  cases selected
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨free,free'⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i z alloc
  obtain ⟨done,leave⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,free,alloc,free',leave⟩

def check (p : Schema.Program) (f : Func) (st : Static.St) (k : StmtKind) : Option Static.St :=
  match k with
  | .Call dst (.Fn j) args ghosts => do
    let g ← p.fns[j]?
    let code ← g.body
    guard (g.intrinsic = none ∧ Calls.declared p g ∧ Calls.gentle f k ∧
      tail p g (Static.begin g) code)
    Calls.callee StaticFlow.borrow p f st dst j args ghosts
  | _ => none

theorem checked (ok : check p f st k = some u) :
    ∃ dst j args ghosts g l i o first sp arg last ep z done,
      k = .Call dst (.Fn j) args ghosts ∧ p.fns[j]? = some g ∧
      g.body = some [⟨call l i o,first,sp⟩,⟨.Return arg,last,ep⟩] ∧
      g.intrinsic = none ∧ Calls.declared p g = true ∧
      Calls.gentle f (.Call dst (.Fn j) args ghosts) = true ∧
      Calls.callee StaticFlow.borrow p f st dst j args ghosts = some u ∧
      Calls.gentle g (call l i o) = true ∧
      BoxOracle.check p g (Static.begin g) l i o = some z ∧
      Calls.gentle g (.Return arg) = true ∧
      StaticFlow.action p g (fun _ => false) (.Return arg) z = some done := by
  unfold check at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨g,fn,body,found,_,⟨plain,decl,quiet,steps⟩,edge⟩ := ok
  obtain ⟨l,i,o,first,sp,arg,last,ep,z,done,rfl,boxQuiet,alloc,exitQuiet,leave⟩ := tailChecked steps
  exact ⟨_,_,_,_,g,l,i,o,first,sp,arg,last,ep,z,done,rfl,fn,found,plain,decl,quiet,
    edge,boxQuiet,alloc,exitQuiet,leave⟩

end Makoto.S1.HostReserve.StaticBox
