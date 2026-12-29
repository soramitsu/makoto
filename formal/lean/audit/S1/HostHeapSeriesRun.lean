import HostHeapSeries

/-! Induction over the remaining Core block. The proof uses the actual
    instruction window in the raw machine at every successor. -/
namespace Makoto.S1.HostReserve.StaticBox.Series
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Raw.Budget} {c : Config Window} {x : Window} {code : Block}
  {args : List Full.Value} {st : Static.St} {cost fuel : Nat}

theorem head {stmt : Stmt} (pos : machine.rest x = stmt :: code) :
    ∃ next, machine.fetch x = some (stmt,next) ∧ machine.rest next = code := by
  have eq := machine.current x
  rw [pos,uncons] at eq
  cases found : machine.fetch x with
  | none => rw [found] at eq; contradiction
  | some pair =>
    obtain ⟨item,next⟩ := pair
    rw [found] at eq
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact ⟨next,by rw [eq.1],eq.2⟩

theorem measured
    (decl : Calls.declared p f = true) (standing : Calls.Stands p f s.host.calls.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (long : Calls.Sized p f (Calls.sizes args) s.host.calls.live.store)
    (sync : Calls.Synced b c s.host.calls) (alone : c.saved = [])
    (top : c.live.stack = [.block x]) (pos : machine.rest x = code)
    (ok : scan p f st code = some cost) (time : c.ticks+cost ≤ b.steps)
    (depth : cost ≠ code.length → 2 ≤ b.depth) (enough : cost ≤ fuel) (stock : fuel ≤ s.stock.length)
    (oracle : Oracle) :
    ∃ out, drive machine (HostReserve.engine obs oracle) p f b fuel c s = .success out ∧
      out.state.ticks = c.ticks + cost ∧ out.history.length = cost ∧
      out.memory.next + 1 = s.next + code.length ∧
      out.memory.host.world = s.host.world ∧ out.memory.host.tape = s.host.tape ∧
      Static.Has p false f.ret out.value ∧
      StaticFlow.Origin.lengths ⟨f,args⟩ p out.memory.host.calls := by
  induction code generalizing x c s st cost fuel with
  | nil => simp [scan] at ok
  | cons stmt rest ih =>
    obtain ⟨op,site,loc⟩ := stmt
    obtain ⟨next,found,after⟩ := head pos
    rw [scan] at ok
    split at ok
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      rw [empty]
      change finish p f st op = some cost at ok
      unfold finish at ok
      split at ok <;> try contradiction
      rename_i arg
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,quiet,done,leave,rfl⟩ := ok
      have bottom : s.host.calls.saved = [] := List.length_eq_zero_iff.mp
        (by rw [← sync.1,alone]; rfl)
      obtain ⟨out,v,ret,shape,final,lengths⟩ := StaticFlow.declaredReturn
        (root := ⟨f,args⟩) rfl long decl live standing bottom quiet leave s.host.world s.host.tape
      let t : Memory obs := {s with host := {s.host with calls := Machine.put s.host.calls out}}
      have returns : HostReserve.perform oracle p s (.Return arg) =
          .ok {data := t,result := some v} := by
        change HostBox.ordinary _ (Machine.perform p ⟨_,s.host.world,s.host.tape⟩ (.Return arg)) = _
        rw [ret]
        rfl
      have resultType : Static.Has p false f.ret v := by
        simp only [Calls.finish,Machine.put,standing.fn,Bool.and_eq_true] at final
        exact Static.fitsHas final.2.1
      cases fuel with
      | zero => omega
      | succ n =>
        exact ⟨_,lastStep top found time alone returns shape final f n,rfl,rfl,rfl,rfl,rfl,resultType,lengths⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨u,k,edgeOk,n,following,rfl⟩ := ok
      have positive : 0 < k := by
        rcases edgeCases edgeOk with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ <;> decide
      have bound := costs following
      rw [List.length_cons] at depth
      have room : k = 3 → c.saved.length+1 < b.depth := by
        rw [alone]
        intro h
        exact depth (by omega)
      obtain ⟨t,out,draw,costBound,fixed,frame,resume⟩ := continueAt live
        (Calls.declaredParts decl).2.1 standing sync (by omega) top found edgeOk (by omega) room
          oracle (fuel-k)
      let m := returned s t out
      let d := Stack.resume c next [] k
      have active : Calls.Stands p f m.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
      have aligned : Calls.Synced b d m.host.calls := ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
      have later : d.ticks+n ≤ b.steps := by change c.ticks+k+n ≤ b.steps; omega
      have supply : fuel-k ≤ m.stock.length := by change fuel-k ≤ t.stock.length; omega
      obtain ⟨answer,result,ticks,hist,used,world,tape,resultType,lengths⟩ :=
        ih active frame (long.fixed fixed) aligned alone rfl after following later
          (fun _ => depth (by omega)) (by omega) supply
      obtain ⟨part,choices,len,run⟩ := resume answer result
      rw [Nat.add_sub_of_le (show k ≤ fuel by omega)] at run
      refine ⟨_,run,?_,?_,?_,world,tape,resultType,lengths⟩
      · change answer.state.ticks = c.ticks+(k+n)
        exact ticks.trans (Nat.add_assoc _ _ _)
      · simp only [List.length_append,len,hist]
      · change answer.memory.next+1 = s.next+(rest.length+1)
        change answer.memory.next+1 = t.next+rest.length at used
        omega

theorem run
    (decl : Calls.declared p f = true) (standing : Calls.Stands p f s.host.calls.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (long : Calls.Sized p f (Calls.sizes args) s.host.calls.live.store)
    (sync : Calls.Synced b c s.host.calls) (alone : c.saved = [])
    (top : c.live.stack = [.block x]) (pos : machine.rest x = code)
    (ok : scan p f st code = some cost) (time : c.ticks+cost ≤ b.steps)
    (depth : 2 ≤ b.depth) (enough : cost ≤ fuel) (stock : fuel ≤ s.stock.length)
    (oracle : Oracle) :
    ∃ out, drive machine (HostReserve.engine obs oracle) p f b fuel c s = .success out ∧
      out.state.ticks = c.ticks + cost ∧ out.history.length = cost ∧
      out.memory.next + 1 = s.next + code.length ∧
      out.memory.host.world = s.host.world ∧ out.memory.host.tape = s.host.tape ∧
      StaticFlow.Origin.lengths ⟨f,args⟩ p out.memory.host.calls := by
  obtain ⟨out,ok,ticks,hist,draw,world,tape,_,long⟩ :=
    measured decl standing live long sync alone top pos ok time (fun _ => depth) enough stock oracle
  exact ⟨out,ok,ticks,hist,draw,world,tape,long⟩

end Makoto.S1.HostReserve.StaticBox.Series
