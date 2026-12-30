import HostHeapLapVisits

/-! An executable entry grammar with a checked loop and an ordinary
    return. On exit, the active frame is sufficient to execute that
    return, including the slice length checks. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def check (p : Schema.Program) (f : Func) (depth patience : Nat) :
    Option (Raw.Loop × Plan) := do
  guard (Calls.declared p f)
  let some [⟨.While head cond inv decs body _,site,_⟩,last] := f.body | none
  let l : Raw.Loop := ⟨site,head,cond,inv,decs,body⟩
  let a ← settle p f l depth patience (Static.begin f)
  guard (Across.exit p f a.leave last.kind)
  return (l,a)

variable {obs : Obs} {req : HostBox.Request obs} {p : Schema.Program} {f : Func}
    {a : Plan} {l : Raw.Loop} {depth patience : Nat}
    {s t : Memory obs} {tick : Nat} {arg : Option Schema.Operand}
    {site : Nat} {loc : Span} {x : Window}

theorem checked (ok : check p f depth patience = some (l,a)) :
    Calls.declared p f = true ∧ Static.Sub p f (Static.begin f) a.start ∧
    Checked p f l a ∧ Static.Sub p f a.back a.start ∧
    ∃ flag src op atSite pos,
      f.body = some [instruction l flag src,⟨.Return op,atSite,pos⟩] ∧
      Across.exit p f a.leave (.Return op) = true := by
  unfold check at ok
  obtain ⟨_,declared,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i h c inv decs body flag site src lastStmt eq
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,passed,_,last,rfl,rfl⟩ := ok
  obtain ⟨sub,good,closed⟩ := settled passed
  simp only [Static.guarded] at declared
  refine ⟨declared,sub,good,closed,?_⟩
  cases lastStmt with
  | mk op pos atSite =>
    change Across.exit p f _ op = true at last
    cases op <;> try contradiction
    exact ⟨flag,src,_,pos,atSite,eq,last⟩

def job (p : Schema.Program) (f : Func) (req : HostBox.Request obs) : Job obs :=
  ⟨p,f,f,req.oracle,req.budget,req.fid,[],Calls.sizes req.args⟩

theorem finish (ready : Ready (job p f req) a.leave t)
    (leave : Across.exit p f a.leave (.Return arg) = true)
    (atEnd : machine.rest x = [⟨.Return arg,site,loc⟩])
    (room : tick < req.budget.steps) (fuel : Nat) :
    ∃ ans, drive machine (HostReserve.engine obs req.oracle) p f req.budget (fuel+1)
      ((job p f req).cfg tick [.block x]) t = .success ans ∧
      ans.state.ticks = tick+1 ∧ ans.history.length = 1 ∧ ans.memory.next = t.next ∧
      Static.Has p false f.ret ans.value := by
  simp only [Across.exit,Bool.and_eq_true,Option.isSome_iff_exists] at leave
  obtain ⟨quiet,_,act⟩ := leave
  have alone : t.host.calls.saved = [] := List.length_eq_zero_iff.mp ready.aligned.1.symm
  obtain ⟨out,v,ret,shape,final,_⟩ := StaticFlow.declaredReturn (m := t.host.calls)
    (root := ⟨f,req.args⟩) rfl ready.sized ready.declared ready.frame ready.active alone
      quiet act t.host.world t.host.tape
  simp only [job] at ret final
  let result := put t 0 t.stock out
  have returns : HostReserve.perform req.oracle p t (.Return arg) =
      .ok {data := result,result := some v} := by
    change HostBox.ordinary _ (Machine.perform p
      ⟨t.host.calls,t.host.world,t.host.tape⟩ (.Return arg)) = _
    rw [ret]
    rfl
  have value : Static.Has p false f.ret v := by
    have fn : p.fns[t.host.calls.live.fid]? = some f := ready.active.fn
    simp only [Calls.finish,Machine.put,fn,Bool.and_eq_true] at final
    exact Static.fitsHas final.2.1
  obtain ⟨_,found,_⟩ := Series.head atEnd
  have last := lastStep (c := (job p f req).cfg tick [.block x]) (k := [])
    (b := req.budget) rfl found room rfl returns shape final f fuel
  exact ⟨_,last,rfl,rfl,rfl,value⟩

#print axioms checked
#print axioms finish
end Makoto.S1.HostReserve.StaticBox.Lap
