import HostHeapVecLine

/-! Evaluate checked vector computations by induction on the actual
    instruction suffix. The final return uses the ordinary static rule. -/
namespace Makoto.S1.HostReserve.StaticVec.Line
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Budget} {c : Config Window} {x : Window} {code : Block}
  {args : List Full.Value} {st : Static.St} {fuel : Nat} {root : Option Nat}

theorem run
    (decl : Calls.declared p f = true) (standing : Calls.Stands p f s.host.calls.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (long : Calls.Sized p f (Calls.sizes args) s.host.calls.live.store)
    (sync : Calls.Synced b c s.host.calls) (alone : c.saved = [])
    (top : c.live.stack = [.block x]) (pos : machine.rest x = code)
    (ok : scan p f st root code = true) (names : tracked s.host.calls.live.store root = true)
    (time : c.ticks+code.length ≤ b.steps) (enough : code.length ≤ fuel)
    (stock : fuel ≤ s.stock.length) (oracle : Oracle) :
    ∃ out, drive machine (HostReserve.engine obs oracle) p f b fuel c s = .success out ∧
      out.state.ticks = c.ticks + code.length ∧ out.history.length = code.length ∧
      out.memory.host.world = s.host.world ∧ out.memory.host.tape = s.host.tape ∧
      Static.Has p false f.ret out.value ∧
      StaticFlow.Origin.lengths ⟨f,args⟩ p out.memory.host.calls := by
  induction code generalizing x c s st root fuel with
  | nil => simp [scan] at ok
  | cons stmt rest ih =>
    rw [scan] at ok
    split at ok
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      subst rest
      have last : StaticBox.Series.scan p f st [stmt] = some 1 := LawfulBEq.eq_of_beq ok
      obtain ⟨out,ran,ticks,hist,_,world,tape,typed,lengths⟩ :=
        StaticBox.Series.measured decl standing live long sync alone top pos last time
          (fun h => (h rfl).elim) enough stock oracle
      exact ⟨out,ran,ticks,hist,world,tape,typed,lengths⟩
    · obtain ⟨op,site,loc⟩ := stmt
      obtain ⟨next,found,after⟩ := StaticBox.Series.head pos
      simp only [Option.any_eq_true,Prod.exists] at ok
      obtain ⟨u,j,checked,following⟩ := ok
      rw [List.length_cons] at time enough
      cases fuel with
      | zero => omega
      | succ n =>
        obtain ⟨t,step,same,frame,fixed,named,cost,world,tape⟩ :=
          continueAt live (Calls.declaredParts decl).2.1 sync (by omega) top found checked names
            (by omega) oracle n
        let d := Stack.resume c next [] 1
        have active : Calls.Stands p f t.host.calls.live := by
          rw [same]
          exact ⟨standing.fn,standing.views,standing.back⟩
        have aligned : Calls.Synced b d t.host.calls := by
          rw [same]
          exact ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
        have later : d.ticks+rest.length ≤ b.steps := by change c.ticks+1+_ ≤ _; omega
        obtain ⟨out,result,ticks,hist,world',tape',typed,lengths⟩ :=
          ih (fuel := n) active frame (long.fixed fixed) aligned alone rfl after following named
            later (by omega) (by omega)
        rw [step,result]
        refine ⟨_,rfl,?_,?_,world'.trans world,tape'.trans tape,typed,lengths⟩
        · change out.state.ticks = c.ticks+(rest.length+1)
          change out.state.ticks = c.ticks+1+rest.length at ticks
          omega
        · exact congrArg Nat.succ hist

#print axioms run
end Makoto.S1.HostReserve.StaticVec.Line
