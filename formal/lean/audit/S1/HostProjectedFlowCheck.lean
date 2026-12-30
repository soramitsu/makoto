import HostProjectedAll
import HostHeapStorageBranch

/-! A syntax-directed checker for nested conditional and loop bodies.
    Merge competing post-states and infer a loop invariant by iterating
    the ordinary static state intersection. Search exhaustion fails shut. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}

abbrev Visit := Static.St → Block → Option (Option Static.St)

def test (p : Schema.Program) (f : Func) (st : Static.St) (o : Schema.Operand) :
    Option Static.St := do
  let (ty,u) ← Static.operand p f st o
  guard (ty = .Bool)
  return u

def continues (visit : Visit) (st : Static.St) (code : Block) : Option Static.St :=
  (visit st code).join

def round (p : Schema.Program) (f : Func) (visit : Visit)
    (head : Block) (cond : Schema.Operand) (body : Block) (st : Static.St) :
    Option Static.Round := do
  let u ← continues visit st head
  let v ← test p f u cond
  let w ← continues visit v body
  return ⟨[w],[v],[]⟩

def check (p : Schema.Program) (f : Func) : Nat → Visit
  | _,st,[] => some (some st)
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := check p f d
    match x.kind with
    | .If c yes no =>
      guard (Calls.gentle f x.kind)
      let mid ← test p f st c
      let left ← continues visit mid yes
      let right ← continues visit mid no
      let joined ← Static.meet [left,right]
      visit joined tail
    | .While head c _ _ body _ =>
      let loop ← Static.settle (round p f visit head c body) (Static.patience f) st
      let leave ← loop.leave.head?
      visit leave tail
    | .Return _ =>
      guard (tail.isEmpty && Across.exit p f st x.kind)
      return none
    | k => visit (← advance p f st k) tail

theorem tested (ok : test p f st cond = some u) :
    Static.operand p f st cond = some (.Bool,u) := by
  simp only [test,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,hit,_,rfl,rfl⟩ := ok
  exact hit

theorem continued {visit : Visit} (ok : continues visit st xs = some u) :
    visit st xs = some (some u) := by
  unfold continues at ok
  cases read : visit st xs <;> rw [read] at ok
  · contradiction
  cases ok
  rfl

theorem invariant {visit : Visit} {r : Static.Round}
    (ok : Static.settle (round p f visit xs cond ys) depth st = some r) :
    ∃ inv u v back, r.leave = [v] ∧ Static.Sub p f st inv ∧
      visit inv xs = some (some u) ∧ Static.operand p f u cond = some (.Bool,v) ∧
      visit v ys = some (some back) ∧ Static.Sub p f back inv := by
  obtain ⟨inv,le,pass,stable⟩ := Static.settled (p := p) (f := f) ok
  simp only [round,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at pass
  obtain ⟨_,head,_,guard,_,body,rfl⟩ := pass
  exact ⟨inv,_,_,_,rfl,le,continued head,tested guard,continued body,stable _ (by simp)⟩

#print axioms tested
#print axioms continued
#print axioms invariant
end Makoto.S1.HostReserve.Projected.Flow
