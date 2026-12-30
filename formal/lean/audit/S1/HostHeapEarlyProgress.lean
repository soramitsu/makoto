import HostHeapEarlyCheck
import HostHeapNestedFinish

/-! Return from an arbitrary reached spine, including a switch inside
    a loop. Complete the actual driver history with that return and
    recover the exact requested time limit. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {req : HostBox.Request obs}
    {n : Nat} {u : Static.St} {c : Config Window} {s : Memory obs} {store : Store}

theorem finish {t : Memory obs} {tick : Nat} {arg : Option Schema.Operand}
    {site : Nat} {loc : Span} {x : Window} {k : Spine Window} {rest : Block}
    (ready : Ready (job p f req) u t)
    (leave : Across.exit p f u (.Return arg) = true)
    (atEnd : machine.rest x = [⟨.Return arg,site,loc⟩] ++ rest)
    (room : tick < req.budget.steps) (fuel : Nat) :
    ∃ ans, drive machine (HostReserve.engine obs req.oracle) p f req.budget (fuel+1)
      ((job p f req).cfg tick (.block x::k)) t = .success ans ∧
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
  have last := lastStep (c := (job p f req).cfg tick (.block x::k)) (k := k)
    (b := req.budget) rfl found room rfl returns shape final f fuel
  exact ⟨_,last,rfl,rfl,rfl,value⟩

theorem returned {xs : Block}
    (route : Runs n (job p f req) (Static.begin f) xs none)
    (ready : Ready (job p f req) (Static.begin f) s)
    (time : n ≤ req.budget.steps)
    (capacity : 1 + n ≤ req.budget.depth)
    (stock : n ≤ s.stock.length) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle) p f
      req.budget n ((job p f req).cfg 0 [.block (machine.start xs)]) s) := by
  rcases completed (tick := 0) route (Nat.le_refl n) ready capacity ⟨by rw [Nat.zero_add];exact time,stock⟩ with
    ⟨i,z,t,long,ran⟩|⟨m,tick,k,t,lo,ran,_,room,out⟩
  · obtain ⟨_,_,hit⟩ := Nested.cutoff (p := p) (f := f) (n := n) (req := req) ran long
    rw [hit];exact ⟨rfl,rfl⟩
  obtain ⟨x,tail,u,arg,site,loc,rest,rfl,place,live,exit⟩ := out
  have timeLeft : tick < req.budget.steps := by
    have cap : tick+(n-m) ≤ req.budget.steps := room.1
    omega
  obtain ⟨ans,done,_,_,_,value⟩ :=
    finish (k := tail) (tick := tick) live exit place timeLeft (n-(m+1))
  obtain ⟨hist,choices,_,run⟩ := Fork.finish ran done
  rw [show m+(n-(m+1)+1) = n by omega] at run
  change drive machine (HostReserve.engine obs req.oracle) p f req.budget n _ s = _ at run
  rw [run]
  exact value

theorem progress (index : p.fns[req.fid]? = some f)
    (ok : Function obs p f req.fuel)
    (cap : 1 + req.fuel ≤ req.budget.depth)
    (init : Raw.beginAt machine p req.fid = some c)
    (prep : Calls.prepare p f req.args = some store) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle)
      p f req.budget req.fuel c (HostBox.start req f store)) := by
  obtain ⟨decl,code,body,scanOk⟩ := ok
  let large := {req with budget := {req.budget with steps := req.budget.steps + req.fuel}}
  let j := job p f large
  let data := HostBox.start large f store
  have initial : Raw.beginAt machine p req.fid = some (j.cfg 0 [.block (machine.start code)]) := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  cases Option.some.inj (init.symm.trans initial)
  obtain ⟨active,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep large.budget req.input
  have positive : 0 < large.budget.depth := by change 0 < req.budget.depth;omega
  have sync : Calls.Synced large.budget (j.cfg 0 [.block (machine.start code)]) data.host.calls :=
    Calls.bootSynced positive initial
  have ready : Ready j (Static.begin f) data := ⟨decl,active,frame,long,sync⟩
  have stockLength : data.stock.length = large.fuel := List.length_range'
  have run := returned (req := large) (s := data) (n := req.fuel)
    (scanOk j rfl rfl) ready (Nat.le_add_left _ _) cap
    (by rw [stockLength];exact Nat.le_refl _)
  have time : req.budget.steps ≤ large.budget.steps := Nat.le_add_right _ _
  rcases StepBudget.compare (cur := machine) (eng := HostReserve.engine obs req.oracle)
    (p := p) (f := f) (c := j.cfg 0 [.block (machine.start code)])
    (s := HostBox.start req f store) (n := req.fuel) time rfl with same | ⟨_,_,cut⟩
  · rw [same];exact run
  rw [cut];exact ⟨rfl,rfl⟩

theorem generated {input : VC.Input} (index : p.fns[input.fid]? = some f)
    (ok : Function obs p f input.fuel) (args : Static.Admissible p f input.args)
    (cap : 1 + input.fuel ≤ input.budget.depth) :
    VC.conditions p input obs true post := by
  obtain ⟨decl,code,body,_⟩ := id ok
  let c : Config Window := ⟨Raw.start machine input.fid code,[],0⟩
  have init : Raw.beginAt machine p input.fid = some c := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  have prep := StaticFlow.initialized decl args
  refine ⟨by omega,f,c,_,index,init,prep,VC.every.mpr ?_⟩
  intro oracle tape
  exact progress (req := VC.actual input oracle tape) index ok cap init prep

#print axioms finish
#print axioms returned
#print axioms progress
#print axioms generated
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
