import HostFlowDynamicVecReturn

/-! Run a checked vector constructor. Every successful path returns
    a vector with no elements, independently of allocator responses. -/
namespace Makoto.S1.HostReserve.StaticVec.Elements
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
    (ok : scan p f st root code = true) (names : Held s.host.calls.live.store root)
    (time : c.ticks+code.length ≤ b.steps) (enough : code.length ≤ fuel)
    (stock : fuel ≤ s.stock.length) (oracle : Oracle) :
    ∃ out, drive machine (HostReserve.engine obs oracle) p f b fuel c s = .success out ∧
      OnlyStorage out.value := by
  induction code generalizing x c s st root fuel with
  | nil => simp [scan] at ok
  | cons stmt rest ih =>
    rw [scan] at ok
    split at ok
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      subst rest
      obtain ⟨op,site,loc⟩ := stmt
      obtain ⟨next,found,_⟩ := StaticBox.Series.head pos
      obtain ⟨last,checked⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨j,rfl,moved⟩ := finalSlot last
      change op = _ at moved
      subst op
      simp only [StaticBox.Series.finish,Option.isSome_iff_exists,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at checked
      obtain ⟨_,_,quiet,_,leave,rfl⟩ := checked
      have bottom : s.host.calls.saved = [] := List.length_eq_zero_iff.mp
        (by rw [← sync.1,alone]; rfl)
      obtain ⟨out,v,ret,shape,final,_⟩ := StaticFlow.declaredReturn
        (root := ⟨f,args⟩) rfl long decl live standing bottom quiet leave s.host.world s.host.tape
      let t : Memory obs := {s with host := {s.host with calls := Machine.put s.host.calls out}}
      have returns : HostReserve.perform oracle p s (.Return (some (.Move j))) =
          .ok {data := t,result := some v} := by
        change HostBox.ordinary _ (Machine.perform p ⟨_,s.host.world,s.host.tape⟩ _) = _
        rw [ret]
        rfl
      cases fuel with
      | zero => simp at enough
      | succ n =>
        exact ⟨_,StaticBox.lastStep top found time alone returns shape final f n,
          readBack live names bottom quiet leave ret⟩
    · obtain ⟨op,site,loc⟩ := stmt
      obtain ⟨next,found,after⟩ := StaticBox.Series.head pos
      simp only [Bool.and_eq_true,Option.any_eq_true,Prod.exists] at ok
      obtain ⟨allowed,u,j,checked,following⟩ := ok
      rw [List.length_cons] at time enough
      cases fuel with
      | zero => omega
      | succ n =>
        obtain ⟨t,step,same,frame,fixed,named,cost⟩ :=
          step live (Calls.declaredParts decl).2.1 sync (by omega) top found checked allowed names
            (by omega) oracle n
        let d := Stack.resume c next [] 1
        have active : Calls.Stands p f t.host.calls.live := by
          rw [same]
          exact ⟨standing.fn,standing.views,standing.back⟩
        have aligned : Calls.Synced b d t.host.calls := by
          rw [same]
          exact ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
        have later : d.ticks+rest.length ≤ b.steps := by change c.ticks+1+_ ≤ _; omega
        obtain ⟨out,result,empty⟩ :=
          ih (fuel := n) active frame (long.fixed fixed) aligned alone rfl after following named
            later (by omega) (by omega)
        rw [step,result]
        exact ⟨_,rfl,empty⟩

#print axioms run
end Makoto.S1.HostReserve.StaticVec.Elements
