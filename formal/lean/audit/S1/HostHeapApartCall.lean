import HostHeapMeasuredEntry

/-! General direct host call. The ordinary scanner uses borrowLend, which
    has no store premise. Here the scanner must establish the supplied
    rule's obligation at the actual point of transfer. -/
namespace Makoto.S1.HostLive
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f g : Func} {st u : Static.St} {m : Calls.State}
  {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
  {obs : Machine.Obs} {code : Block}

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
theorem callStepWith {rule : Calls.Rule} {needs : Calls.Needs}
    (law : Calls.Lends rule needs) (fn : p.fns[i]? = some g) (body : g.body = some code)
    (plain : g.intrinsic = none) (decl : Calls.declared p g = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (closed : Static.Closed p f) (standing : Calls.Stands p f m.live)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (ok : Calls.callee rule p f st dst i args ghosts = some u)
    (duty : needs p f g m.live.store args)
    (w : Effects.World) (rs : Machine.Tape obs) :
    (Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) = .error .limit ∧ m.room = 0) ∨
    ∃ child up, Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) =
      .ok {data := ⟨⟨child,m.input,up::m.saved,m.room-1⟩,w,rs⟩} ∧ 0 < m.room ∧
      Calls.Stands p g child ∧ child.fid = i ∧ child.dst = dst ∧
      StaticSite.Frame p g (Calls.viewsOf g) (Static.begin g) ⟨child,m.input,up::m.saved,m.room-1⟩ ∧
      up.back = m.live.back ∧ up.dst = m.live.dst ∧ Calls.Stands p f up ∧ Full.typed p f up.store = true ∧ TicketTypes f up.store ∧
      Calls.Fixed p f m.live.store up.store ∧
      ∃ L, Calls.Sized p g L child.store ∧ Calls.Waits p f g L up child.back dst u := by
  rw [direct fn body plain standing quiet]
  simp only [Calls.callee,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,⟨_,noGhosts⟩,z,rule,deliver⟩ := ok
  obtain ⟨enough,ty,frame⟩ := Calls.declaredParts decl
  obtain ⟨clear,clear'⟩ := Calls.quietArgs quiet
  obtain ⟨vs,looks,back,t,given,steady,views,muts,types,held,home⟩ :=
    law.ok closed ty live.model frame rule clear' duty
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
  have kept : TicketTypes f up.store := live.tickets.lent given
  have model : Static.Models p g (Static.begin g) fresh := Calls.freshModels enough (Calls.lendLength given) types
  refine .inr ⟨child,up,by rw [ran]; rfl,room,⟨fn,views,muts⟩,rfl,rfl,
    ⟨fn,views,?_,model,TicketTypes.empty rfl⟩,rfl,rfl,⟨standing.fn,standing.views,standing.back⟩,held,kept,
    fun _ _ _ _ => Calls.lentStays given,Calls.sizes vs,?_,
    Calls.delivers (up := up) standing.views clear home deliver⟩
  · have shape := live.shape
    simp only [Calls.shape,Calls.State.acts,List.all_cons,child,up,fn,standing.fn,Bool.and_eq_true] at shape ⊢
    exact ⟨Static.shaped ty model,held,shape.2⟩
  · intro l d v _ _ at'
    rcases Static.padded at' with here | ⟨_,rfl⟩
    · exact .inr (by simp [Calls.sizes,here])
    · exact .inl rfl

#print axioms callStepWith
end StaticFlow
end Makoto.S1.HostLive
