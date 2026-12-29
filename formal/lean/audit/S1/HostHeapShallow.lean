import HostHeapSeriesWhole

/-! The additional depth used by the series is necessary exactly when
    its cost exceeds its statement count. With a shallow stack, a checked
    caller can still run the direct operations preceding its first call. -/
namespace Makoto.S1.HostReserve.StaticBox.Series
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Raw.Budget} {c : Config Window} {x : Window} {code : Block}
  {st : Static.St} {cost fuel : Nat}

theorem shallow
    (closed : Static.Closed p f) (standing : Calls.Stands p f s.host.calls.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (room : s.host.calls.room = 0)
    (top : c.live.stack = [.block x]) (pos : machine.rest x = code)
    (ok : scan p f st code = some cost) (needed : code.length < cost)
    (time : c.ticks+cost ≤ b.steps)
    (enough : cost ≤ fuel) (stock : fuel ≤ s.stock.length) (oracle : Oracle) :
    ∃ site ticks, drive machine (HostReserve.engine obs oracle) p f b fuel c s =
      .rejected .limit site ticks := by
  induction code generalizing x c s st cost fuel with
  | nil => simp [scan] at ok
  | cons stmt rest ih =>
    obtain ⟨op,site,loc⟩ := stmt
    obtain ⟨next,found,after⟩ := head pos
    rw [scan] at ok
    split at ok
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      rw [empty,List.length_cons,List.length_nil] at needed
      unfold finish at ok
      split at ok <;> try contradiction
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok
      omega
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨u,k,edgeOk,n,following,rfl⟩ := ok
    change edge p f st op = some (u,k) at edgeOk
    rw [List.length_cons] at needed
    obtain ⟨fuel,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have positive : 0 < s.stock.length := by omega
    obtain ⟨id,ids,names⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos positive)
    rcases edgeCases edgeOk with ⟨helper,rfl⟩ | ⟨l,i,o,rfl,quiet,alloc,rfl⟩
    · obtain ⟨dst,j,args,ghosts,g,l,i,o,first,sp,arg,last,ep,z,done,rfl,fn,body,plain,
        decl,quiet,callee,ready,alloc,exitQuiet,leave⟩ := checked helper
      rcases roundTrip fn body plain decl live closed standing quiet callee names ready alloc exitQuiet
          leave oracle with ⟨fail,_⟩ | ⟨_,_,_,_,hasRoom,_⟩
      · have spentOk : spent machine b c = false := by
          simp [spent,top,found]; omega
        have run : effectAt machine (HostReserve.engine obs oracle) p f s c.live.stack = .error .limit := by
          rw [top,effectAt,found]
          exact fail
        rw [drive]
        simp only [spentOk,Bool.false_eq_true,if_false,run]
        exact ⟨_,_,rfl⟩
      · omega
    obtain ⟨t,placed,frame,_,answer⟩ := progress closed live names alloc quiet oracle
    have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
      rw [Static.fetched' top found (by omega) rfl,nextOp alloc]
      rfl
    have active : Calls.Stands p f (commit s t).host.calls.live :=
      ⟨standing.fn,standing.views,standing.back⟩
    have supply : fuel ≤ (commit s t).stock.length := by
      have bound : s.stock.length ≤ t.stock.length + 1 := BoxOracle.enough answer
      change fuel ≤ t.stock.length
      omega
    have later : (Stack.resume c next [] 1).ticks + n ≤ b.steps := by
      change c.ticks+1+n ≤ b.steps
      omega
    obtain ⟨i,ticks,cut⟩ := ih active frame room rfl after following (by omega) later (by omega) supply
    rw [Stack.proceed top found (by omega) placed frame.shape event,cut]
    exact ⟨i,ticks,rfl⟩

end Makoto.S1.HostReserve.StaticBox.Series
