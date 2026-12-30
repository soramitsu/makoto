import HostProjectedCallsCheck

/-! The scanner records the state expected at the end of a block.
    A suspended program counter therefore carries the whole checked
    suffix, including the continuation of any enclosing loop. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}

structure Cycle (p : Schema.Program) (ids : List Nat) (f : Func) (l : Raw.Loop)
    (inv u v back : Static.St) : Prop where
  head : Code p ids f inv l.head (some u)
  test : Static.operand p f u l.cond = some (.Bool,v)
  body : Code p ids f v l.body (some back)
  stable : Static.Sub p f back inv

inductive Route (p : Schema.Program) (ids : List Nat) (f : Func) :
    Static.St → Spine Window → Prop
  | block {x k st u post : _} (sub : Static.Sub p f st u)
      (code : Code p ids f u (machine.rest x) post)
      (next : ∀ v, post = some v → Route p ids f v k) :
      Route p ids f st (.block x::k)
  | top {inv u v back l k first : _}
      (cycle : Cycle p ids f l inv u v back) (next : Route p ids f v k) :
      Route p ids f inv (.loop l .top first::k)
  | head {inv u v back l k : _}
      (cycle : Cycle p ids f l inv u v back) (next : Route p ids f v k) :
      Route p ids f u (.loop l .head false::k)
  | body {inv u v back l k : _}
      (cycle : Cycle p ids f l inv u v back) (next : Route p ids f v k) :
      Route p ids f back (.loop l .body false::k)

theorem beginBlock (checked : Code p ids f st code (some u)) (next : Route p ids f u k) :
    Route p ids f st (.block (machine.start code)::k) := by
  apply Route.block (u := st) (post := some u) .refl
  · rw [machine.init]; exact checked
  rintro _ eq
  cases eq
  exact next

theorem initial (checked : Code p ids f st code none) :
    Route p ids f st [.block (machine.start code)] := by
  apply Route.block (u := st) (post := none) .refl
  · rw [machine.init]; exact checked
  intro _ no
  contradiction

theorem localCases (ok : localStep p ids f st op = some u) :
    advance p f st op = some u ∨
    ∃ dst i args ghosts g, op = .Call dst (.Fn i) args ghosts ∧
      i ∈ ids ∧ p.fns[i]? = some g ∧ g.intrinsic = none ∧
      Calls.gentle f op = true ∧
      Calls.callee StaticFlow.borrow p f st dst i args ghosts = some u := by
  unfold localStep at ok
  split at ok
  · exact .inl (by cases ok;assumption)
  unfold Reentrant.user at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,mem,_,fn,_,⟨plain,quiet⟩,edge⟩ := ok
  exact .inr ⟨_,_,_,_,_,rfl,mem,fn,plain,quiet,edge⟩

#print axioms beginBlock
#print axioms initial
#print axioms localCases
end Makoto.S1.HostReserve.Projected.CallsFlow
