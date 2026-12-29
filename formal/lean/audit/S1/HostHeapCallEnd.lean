import HostHeapCallDrive
import HostFlowReturn

/-! Finish a checked allocation and return in the root frame. The
    result records the actual data and control history of both steps. -/
namespace Makoto.S1.HostReserve.StaticBox
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s t : Memory obs}
  {b : Raw.Budget} {c : Config Window} {x next : Window} {k : Spine Window}
  {site : Nat} {loc : Span} {st : Static.St} {arg : Option Schema.Operand}
  {oracle : Oracle} {v : Full.Value}

theorem lastStep (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨.Return arg,site,loc⟩,next)) (time : c.ticks < b.steps)
    (alone : c.saved = [])
    (run : HostReserve.perform oracle p s (.Return arg) = .ok {data := t,result := some v})
    (shape : Calls.shape p t.host.calls = true)
    (finish : Calls.finish p t.host.calls v = true) (root : Func) (n : Nat) :
    drive machine (HostReserve.engine obs oracle) p root b (n+1) c s =
      .success ⟨Stack.resume c next k 1,t,v,[{}],[t]⟩ := by
  have unpaid : spent machine b c = false := by
    simp [spent,top,found,Nat.not_le.mpr time]
  have action : effectAt machine (HostReserve.engine obs oracle) p root s c.live.stack =
      .ok {data := t,result := some v} := by
    rw [top,effectAt,found]
    exact run
  have well : (HostReserve.engine obs oracle).shape p root t = true := shape
  have finished : (HostReserve.engine obs oracle).finish p root t v = true := finish
  have event : Raw.step machine p b {} c = ⟨.ret,.returned,Stack.resume c next k 1⟩ := by
    rw [Static.fetched' top found time rfl]
    simp only [Raw.plan,Bool.false_eq_true,if_false,Raw.act,alone,Stack.resume]
  rw [drive]
  simp only [unpaid,Bool.false_eq_true,if_false,action,well,if_true,event,finished]

theorem finishTail {args : List Full.Value} {first last : Stmt} {mid endPc : Window}
    (decl : Calls.declared p f = true) (standing : Calls.Stands p f s.host.calls.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (long : Calls.Sized p f (Calls.sizes args) s.host.calls.live.store)
    (bottom : s.host.calls.saved = []) (alone : c.saved = [])
    (top : c.live.stack = .block x :: k)
    (one : machine.fetch x = some (first,mid)) (two : machine.fetch mid = some (last,endPc))
    (ok : tail p f st [first,last] = true)
    (time : c.ticks+2 ≤ b.steps) (stock : 0 < s.stock.length) (oracle : Oracle) (n : Nat) :
    ∃ t out v l o,
      drive machine (HostReserve.engine obs oracle) p f b (n+2) c s =
        .success ⟨Stack.resume c endPc k 2,returned s t out,v,[{},{}],[commit s t,returned s t out]⟩ ∧
      BoxOracle.Response oracle (box s) l o t ∧
      StaticFlow.Origin.lengths ⟨f,args⟩ p (returned s t out).host.calls := by
  obtain ⟨l,i,o,firstSite,sp,op,lastSite,ep,z,done,code,quiet,alloc,free,leave⟩ := tailChecked ok
  simp only [List.cons.injEq] at code
  obtain ⟨rfl,rfl,_⟩ := code
  obtain ⟨id,ids,names⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
  obtain ⟨t,ran,frame,fixed,answer⟩ := progress (Calls.declaredParts decl).2.1 live names alloc quiet oracle
  have active : Calls.Stands p f (Machine.put s.host.calls t.store).live :=
    ⟨standing.fn,standing.views,standing.back⟩
  obtain ⟨out,v,ret,shape,finish,lengths⟩ := StaticFlow.declaredReturn
    (root := ⟨f,args⟩) rfl (long.fixed fixed) decl frame active bottom free leave s.host.world s.host.tape
  have returns : HostReserve.perform oracle p (commit s t) (.Return op) =
      .ok {data := returned s t out,result := some v} := by
    change HostBox.ordinary _ (Machine.perform p ⟨_,s.host.world,s.host.tape⟩ (.Return op)) = _
    rw [ret]
    rfl
  have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c mid k 1⟩ := by
    rw [Static.fetched' top one (by omega) rfl,nextOp alloc]
    rfl
  have more : (Stack.resume c mid k 1).ticks < b.steps := by dsimp [Stack.resume]; omega
  refine ⟨t,out,v,l,o,?_,answer,lengths⟩
  rw [Stack.proceed top one (by omega) ran frame.shape event,
      lastStep (k := k) rfl two more alone returns shape finish]
  rfl

end Makoto.S1.HostReserve.StaticBox
