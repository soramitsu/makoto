import HostFlowState
import HostStackBorrow

/-! A direct call with value arguments and shared loans. Parameter passing preserves
    ticket destinations in the suspended activation. A fresh activation
    starts with no tickets. Neither transition needs a host reply. -/
namespace Makoto.S1.HostLive
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f g : Func} {st u : Static.St} {m : Calls.State}
  {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
  {obs : Machine.Obs} {code : Block}

namespace TicketTypes

variable {s t : Store} {looks : Calls.Loans} {back : Calls.Targets}
  {v : Full.Value} {outs : List (Option Schema.Place × Full.Value)}

theorem passed {slice : Bool} {mode : ParamMode} {a : Arg} (tickets : TicketTypes f s)
    (ok : Calls.pass p slice s i mode a = some (v,looks,back,t)) : TicketTypes f t := by
  cases mode <;> cases a <;>
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists,reduceCtorEq] at ok
  all_goals first
    | obtain ⟨_,_,read,_,_,_,rfl⟩ := ok; exact tickets.read read
    | obtain ⟨_,_,take,_,_,_,rfl⟩ := ok; exact tickets.taken take
    | obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact tickets
    | obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok; exact tickets

theorem lent {e : Nat → Bool} {qs : List Param} {vs : List Full.Value} (tickets : TicketTypes f s)
    (ok : Calls.lend p e s i qs args = some (vs,looks,back,t)) : TicketTypes f t := by
  induction qs generalizing s i args vs looks back with
  | nil => cases args <;> cases ok; exact tickets
  | cons q qs ih =>
    cases args with
    | nil => cases ok
    | cons a args =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨_,_,_,_,one,_,_,_,_,rest,_,_,_,rfl⟩ := ok
      exact ih (tickets.passed one) rest

theorem restored {views : List Nat} (tickets : TicketTypes f s)
    (ok : Calls.restore views outs s = some t) : TicketTypes f t := by
  induction outs generalizing s with
  | nil => cases ok; exact tickets
  | cons pair outs ih =>
    obtain ⟨q,x⟩ := pair
    cases q <;> simp only [Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    · exact ih tickets ok.choose_spec.2
    · obtain ⟨_,_,_,write,rest⟩ := ok
      exact ih (tickets.given write) rest

theorem resumed {up : Calls.Act} (tickets : TicketTypes f up.store)
    (ok : Calls.resume up dst outs v = some t) : TicketTypes f t := by
  simp only [Calls.resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,back,put⟩ := ok
  have kept := tickets.restored back
  cases dst <;> simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at put
  · obtain ⟨_,_,rfl⟩ := put
    exact kept
  · exact kept.assigned put.choose_spec.2

end TicketTypes

namespace StaticFlow

private theorem direct (fn : p.fns[i]? = some g) (body : g.body = some code)
    (plain : g.intrinsic = none) (standing : Calls.Stands p f m.live)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) =
      Machine.ordinary ⟨m,w,rs⟩ (Calls.call p m dst i args ghosts) := by
  have unmarked : Machine.marked p (.Call dst (.Fn i) args ghosts) = false := by
    simp [Machine.marked,fn,plain]
  have reach : Calls.reach p m dst i args ghosts = Calls.call p m dst i args ghosts := by
    simp only [Calls.reach,fn,must,Bind.bind,Except.bind,Calls.opOf,body,Calls.output,Calls.readTarget,
      Option.isSome_some,Bool.true_or,if_true,Bool.false_eq_true,if_false]
  simp only [Machine.perform,unmarked,Bool.false_eq_true,if_false,Calls.performCall standing quiet,reach]

/-- Direct call for a checked caller and a declared callee. No assumption
    on any other function body is needed at the call boundary. -/
theorem callStep (fn : p.fns[i]? = some g) (body : g.body = some code)
    (plain : g.intrinsic = none) (decl : Calls.declared p g = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (closed : Static.Closed p f) (standing : Calls.Stands p f m.live)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (ok : Calls.callee borrow p f st dst i args ghosts = some u)
    (w : Effects.World) (rs : Machine.Tape obs) :
    (Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) = .error .limit ∧ m.room = 0) ∨
    ∃ child up, Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) =
      .ok {data := ⟨⟨child,m.input,up::m.saved,m.room-1⟩,w,rs⟩} ∧ 0 < m.room ∧
      Calls.Stands p g child ∧ child.fid = i ∧ child.back = [] ∧ child.dst = dst ∧
      StaticSite.Frame p g (Calls.viewsOf g) (Static.begin g) ⟨child,m.input,up::m.saved,m.room-1⟩ ∧
      up.back = m.live.back ∧ up.dst = m.live.dst ∧ Calls.Stands p f up ∧ Full.typed p f up.store = true ∧ TicketTypes f up.store ∧
      ∀ v, Static.Has p false g.ret v → ∃ t, Calls.resume up dst [] v = some t ∧
        Static.Models p f u t ∧ TicketTypes f t := by
  rw [direct fn body plain standing quiet]
  simp only [Calls.callee,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,⟨_,noGhosts⟩,z,rule,deliver⟩ := ok
  obtain ⟨enough,ty,frame⟩ := Calls.declaredParts decl
  obtain ⟨clear,clear'⟩ := Calls.quietArgs quiet
  obtain ⟨vs,looks,back,t,given,steady,views,muts,types,held,home⟩ :=
    borrowLend.ok closed ty live.model frame rule clear' trivial
  have sig : (Calls.signature g && ghosts.isEmpty) = true := by
    simp [Calls.signature,body,frame,noGhosts]
  rcases Nat.eq_zero_or_pos m.room with none | room
  · have failed : Calls.call p m dst i args ghosts = .error .limit := by
      simp only [Calls.call,bindError,mustOk,reqOk,Prod.exists]
      exact .inr ⟨g,fn,.inr ⟨(),sig,.inr ⟨vs,looks,back,t,given,
        .inr ⟨(),steady,.inl (by simp [none,require])⟩⟩⟩⟩
    exact .inl ⟨by rw [failed]; rfl,none⟩
  let fresh : Store := ⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩
  let child : Calls.Act := ⟨i,fresh,looks.map (·.1),back,dst⟩
  let up := {m.live with store := t}
  have ran : Calls.call p m dst i args ghosts = .ok {data := ⟨child,m.input,up::m.saved,m.room-1⟩} := by
    simp only [Calls.call,bindOk,mustOk,reqOk,pureOk,Prod.exists]
    exact ⟨g,fn,(),sig,vs,looks,back,t,given,(),steady,(),by simpa using room,rfl⟩
  have noBack : back = [] := by
    simpa [noBack rule] using muts
  have kept : TicketTypes f up.store := live.tickets.lent given
  have model : Static.Models p g (Static.begin g) fresh := Calls.freshModels enough (Calls.lendLength given) types
  refine .inr ⟨child,up,by rw [ran]; rfl,room,⟨fn,views,muts⟩,rfl,noBack,rfl,
    ⟨fn,views,?_,model,TicketTypes.empty rfl⟩,rfl,rfl,⟨standing.fn,standing.views,standing.back⟩,held,kept,?_⟩
  · have shape := live.shape
    simp only [Calls.shape,Calls.State.acts,List.all_cons,child,up,fn,standing.fn,Bool.and_eq_true] at shape ⊢
    exact ⟨Static.shaped ty model,held,shape.2⟩
  · intro v val
    have emptyOut : Calls.Returns p g (Calls.sizes vs) back [] := by simp [Calls.Returns,noBack]
    obtain ⟨out,resumed,after,_⟩ :=
      Calls.delivers (up := up) standing.views clear home deliver [] v emptyOut val
    exact ⟨out,resumed,after,kept.resumed resumed⟩

#print axioms TicketTypes.lent
#print axioms TicketTypes.resumed
#print axioms callStep
end StaticFlow
end Makoto.S1.HostLive
