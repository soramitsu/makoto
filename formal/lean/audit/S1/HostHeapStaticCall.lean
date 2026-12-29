import HostHeapStaticBox

/-! A direct call to a function that performs a single allocation then
    returns. The child can run inside an arbitrary suspended call chain.
    The three effects use the actual mixed engine and one allocation tape. -/
namespace Makoto.S1.HostReserve.StaticBox
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {obs : Obs} {p : Schema.Program} {f g : Func} {s : Memory obs}
    {l i j : Nat} {o : Schema.Operand} {arg : Option Schema.Operand} {st z u : Static.St}
    {a : Nat} {ids : List Nat} {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
    {first last : Nat} {sp ep : Span} {done : Static.Out}

/-- The child starts with the same host world, host tape, and allocation
    stream. The parent is suspended, with its argument loans in force. -/
def entered (s : Memory obs) (child up : Calls.Act) : Memory obs :=
  {s with host := {s.host with calls :=
    ⟨child,s.host.calls.input,up::s.host.calls.saved,s.host.calls.room-1⟩}}

/-- Only the caller's live store and the allocation cursor/stock change
    across the entire call. The saved outer stack and room are restored. -/
def returned (s : Memory obs) (t : BoxOracle.State) (out : Store) : Memory obs :=
  ⟨{s.host with calls := Machine.put s.host.calls out},t.next,t.stock⟩

theorem roundTrip
    (fn : p.fns[j]? = some g)
    (body : g.body = some [⟨call l i o,first,sp⟩,⟨.Return arg,last,ep⟩])
    (plain : g.intrinsic = none) (decl : Calls.declared p g = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (standing : Calls.Stands p f s.host.calls.live)
    (quiet : Calls.gentle f (.Call dst (.Fn j) args ghosts) = true)
    (ok : Calls.callee StaticFlow.borrow p f st dst j args ghosts = some u)
    (stock : s.stock = a::ids) (boxQuiet : Calls.gentle g (call l i o) = true)
    (alloc : BoxOracle.check p g (Static.begin g) l i o = some z)
    (exitQuiet : Calls.gentle g (.Return arg) = true)
    (leave : StaticFlow.action p g (fun _ => false) (.Return arg) z = some done)
    (oracle : Oracle) :
    (HostReserve.perform oracle p s (.Call dst (.Fn j) args ghosts) = .error .limit ∧
      s.host.calls.room = 0) ∨
    ∃ child up t out, 0 < s.host.calls.room ∧ child.fid = j ∧
      HostReserve.perform oracle p s (.Call dst (.Fn j) args ghosts) =
        .ok {data := entered s child up} ∧
      HostReserve.perform oracle p (entered s child up) (call l i o) =
        .ok {data := commit (entered s child up) t} ∧
      HostReserve.perform oracle p (commit (entered s child up) t) (.Return arg) =
        .ok {data := returned s t out} ∧
      Calls.shape p (entered s child up).host.calls = true ∧
      Calls.shape p (commit (entered s child up) t).host.calls = true ∧
      BoxOracle.Response oracle (box (entered s child up)) l o t ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (returned s t out).host.calls := by
  have ordinary : HostReserve.perform oracle p s (.Call dst (.Fn j) args ghosts) =
      HostBox.ordinary s (Machine.perform p ⟨s.host.calls,s.host.world,s.host.tape⟩
        (.Call dst (.Fn j) args ghosts)) := by
    simp [HostReserve.perform,HostReserve.marked,HostBox.perform,HostBox.marked,fn,plain]
  rcases StaticFlow.callStep fn body plain decl live closed standing quiet ok
    s.host.world s.host.tape with ⟨fail,empty⟩ | enteredOk
  · exact .inl ⟨by rw [ordinary,fail]; rfl,empty⟩
  obtain ⟨child,up,start,room,active,fid,dest,frame,back,slot,parent,_,tickets,suspended,
    L,long,wait⟩ := enteredOk
  obtain ⟨_,ty,_⟩ := Calls.declaredParts decl
  obtain ⟨t,placed,current,fixed,answer⟩ :=
    progress (s := entered s child up) ty frame stock alloc boxQuiet oracle
  have active' : Calls.Stands p g (Machine.put (entered s child up).host.calls t.store).live :=
    ⟨active.fn,active.views,active.back⟩
  rw [← dest] at wait
  obtain ⟨out,restored,kept,home⟩ := StaticFlow.stackReturn decl current active' rfl
    (long.fixed fixed) exitQuiet leave tickets wait parent closed s.host.world s.host.tape
  have identity : up.fid = s.host.calls.live.fid := by
    have notHost : Machine.marked p (.Call dst (.Fn j) args ghosts) = false := by
      simp [Machine.marked,fn,plain]
    simp only [Machine.perform,notHost,Bool.false_eq_true,if_false,
      Calls.performCall standing quiet] at start
    cases ran : Calls.reach p s.host.calls dst j args ghosts with
    | error e => rw [ran] at start; contradiction
    | ok d =>
      rw [ran] at start
      simp only [Calls.reach,fn,must,Bind.bind,Except.bind,Calls.opOf,body,Calls.output,Calls.readTarget,
        Option.isSome_some,Bool.true_or,if_true,Bool.false_eq_true,if_false] at ran
      simp only [Calls.call,bindOk,reqOk,mustOk,pureOk,Prod.exists] at ran
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := ran
      cases eq
      cases start
      rfl
  have restoredAct : {up with store := out} = {s.host.calls.live with store := out} := by
    simp [identity,parent.views,standing.views,back,slot]
  have capacity : s.host.calls.room-1+1 = s.host.calls.room := by omega
  right
  refine ⟨child,up,t,out,room,fid,?_,placed,?_,frame.shape,current.shape,answer,?_,?_⟩
  · rw [ordinary,start]; rfl
  · change HostBox.ordinary _ (Machine.perform p ⟨_,s.host.world,s.host.tape⟩ (.Return arg)) = _
    rw [restored]
    simp only [Machine.put,entered,restoredAct,capacity]
    rfl
  · exact fun k d atK slice => (suspended k d atK slice).trans (kept k d atK slice)
  · simp only [Machine.put,entered,restoredAct,capacity] at home
    exact home

end Makoto.S1.HostReserve.StaticBox
