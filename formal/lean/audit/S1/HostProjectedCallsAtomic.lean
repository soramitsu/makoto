import HostProjectedCallsReturn

/-! A projected mutation cannot touch the suspended stack. Transfer
    the active frame and retain the entire suspended owner invariant. -/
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
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

theorem effect (h : Active p ids root a f L st fid saved m)
    (stock : 0 < m.stock.length) (ok : advance p f st op = some u)
    (site : Nat) (loc : Schema.Span) :
    BadIndex m op ∧ perform a.oracle p m op = .error .bounds ∨
    ∃ z, perform a.oracle p m op = .ok {data := z} ∧ Active p ids root a f L u fid saved z ∧
      Raw.plan p {} ⟨op,site,loc⟩ = .next := by
  have closed := (Calls.declaredParts h.decl).2.1
  unfold advance at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,quiet,valid⟩ := ok
    rcases indexStep h.names h.active closed valid quiet a.oracle with
      ⟨bad,fail⟩|⟨t,run,fixed,frame,names⟩
    · exact .inl ⟨⟨_,_,_,rfl,bad⟩,fail⟩
    exact .inr ⟨_,run,h.updated rfl fixed frame names,rfl⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,projected,⟨r,w⟩,pass,rfl⟩ := ok
    obtain ⟨_,_,supply⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
    obtain ⟨_,_,_,z,run,post⟩ := Projected.progress pass projected closed h.active h.names supply a.oracle
    have host := leavesHost (a := a) projected (Projected.checked pass).marked.1 run
    exact .inr ⟨z,run,h.updated host post.fixed post.frame post.named,(Projected.checked pass).nextOp site loc⟩
  obtain ⟨_,run,fixed,frame,names,plan⟩ := Field.effect (site := site) (loc := loc)
    h.names h.active closed ok a.oracle
  exact .inr ⟨_,extendsSuccess run,h.updated rfl fixed frame names,plan⟩

theorem atomic (table : Family p ids) (h : Active p ids root a f L st fid saved m)
    (found : machine.fetch x = some (⟨op,site,loc⟩,y))
    (checked : localStep p ids f st op = some u) (rest : Route p ids f u (.block y::k))
    (room : tick < a.budget.steps) (stock : 0 < m.stock.length) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  rcases localCases checked with localOk|⟨_,_,_,_,_,rfl,mem,fn,plain,quiet,edge⟩
  · rcases effect h stock localOk site loc with ⟨bad,reject⟩ | ⟨z,ran,after,plan⟩
    · refine .fault ⟨_,_,_,_,_,_,rfl,found,bad⟩ ?_
      simp only [pc,frame,effectAt,found]
      exact reject
    apply moves (advice := {}) (mark := .next) (tick := tick+1) after rest
    · simp only [pc,frame,effectAt,found]
      exact ran
    rw [Static.fetched' (k := k) rfl found room rfl,plan]
    rfl
  exact invoke table h found mem fn plain quiet edge rest room

#print axioms effect
#print axioms atomic
end Makoto.S1.HostReserve.Projected.CallsFlow
