import HostHeapLapCheck

/-! Lift checked blocks to paths that include the uncharged pop.
    Keep an arbitrary caller and outer continuation throughout. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Job (obs : Obs) where
  p : Schema.Program
  f : Func
  root : Func
  oracle : Oracle
  b : Raw.Budget
  fid : Nat
  saved : List (Raw.Frame Window)
  lengths : Nat → Nat

variable {obs : Obs}

def Job.cfg (j : Job obs) (tick : Nat) (k : Spine Window) : Config Window :=
  ⟨⟨j.fid,k,false,false⟩,j.saved,tick⟩

def Job.path (j : Job obs) (n : Nat) (tick : Nat) (k : Spine Window) (s : Memory obs)
    (at' : Nat) (m : Spine Window) (t : Memory obs) : Prop :=
  Across.path j.p j.root j.b j.oracle n (j.cfg tick k) s (j.cfg at' m) t

structure Ready (j : Job obs) (st : Static.St) (s : Memory obs) : Prop where
  declared : Calls.declared j.p j.f = true
  active : Calls.Stands j.p j.f s.host.calls.live
  frame : StaticSite.Frame j.p j.f (Calls.viewsOf j.f) st s.host.calls
  sized : Calls.Sized j.p j.f j.lengths s.host.calls.live.store
  aligned : Calls.Synced j.b (j.cfg 0 []) s.host.calls

variable {j : Job obs} {st u : Static.St} {k m v : Spine Window}
    {s t r : Memory obs} {tick at' done n d : Nat} {l : Raw.Loop} {a : Plan}

theorem join (one : j.path n tick k s at' m t) (two : j.path d at' m t done v r) :
    j.path (n+d) tick k s done v r := Fork.join one two

theorem Ready.weaken (ok : Ready j st s) (sub : Static.Sub j.p j.f st u) :
    Ready j u s :=
  ⟨ok.declared,ok.active,⟨ok.frame.active,ok.frame.shared,ok.frame.shape,
    sub _ ok.frame.model,ok.frame.tickets⟩,ok.sized,ok.aligned⟩

theorem Ready.write (ok : Ready j st s) {out : Store}
    (frame : StaticSite.Frame j.p j.f (Calls.viewsOf j.f) u (Machine.put s.host.calls out))
    (fixed : Calls.Fixed j.p j.f s.host.calls.live.store out)
    (draws : Nat) (stock : List Nat) : Ready j u (put s draws stock out) :=
  ⟨ok.declared,⟨ok.active.fn,ok.active.views,ok.active.back⟩,frame,ok.sized.fixed fixed,
    ⟨ok.aligned.1,ok.aligned.2.1,ok.aligned.2.2.1,ok.aligned.2.2.2⟩⟩

theorem pop {x : Window} (pos : machine.rest x = []) (ok : Ready j st s) :
    j.path 1 tick (.block x::k) s tick k s := by
  have none : machine.fetch x = none := by
    have current := machine.current x
    rw [pos,uncons] at current
    exact Option.map_eq_none_iff.mp current
  have move : Raw.step machine j.p j.b {} (j.cfg tick (.block x::k)) =
      ⟨.pop,.running,j.cfg tick k⟩ := by
    simp [Raw.step,dispatch,Job.cfg,none,fetch,moving,Config.set]
  refine Live.more (d := {data := s}) ⟨?_,ok.frame.shape,?_,rfl⟩ ?_
  · change effectAt machine (HostReserve.engine obs j.oracle) j.p j.root s (.block x::k) = _
    rw [effectAt,none]
  · exact congrArg Event.status move
  · rw [move];exact .here ..

theorem block {code : Block} {cost : Cost} (run : Fork.Runs j.p j.f st code u cost)
    (ok : Ready j st s) (time : tick + cost.ticks ≤ j.b.steps)
    (depth : j.saved.length + 1 + cost.extra ≤ j.b.depth)
    (room : cost.draws ≤ s.stock.length) (k : Spine Window) :
    ∃ t ticks moves, ticks ≤ cost.ticks ∧ moves ≤ 2*ticks+1 ∧
      t.next ≤ s.next + cost.draws ∧ s.stock.length ≤ t.stock.length + cost.draws ∧
      Ready j u t ∧ j.path moves tick (.block (machine.start code)::k) s (tick+ticks) k t := by
  obtain ⟨x,ids,out,c,d,n,pos,tc,dc,mc,used,fixed,typed,ran⟩ :=
    run (s := s) (fid := j.fid) (x := machine.start code) (k := k) (saved := j.saved)
      (tick := tick) (rest := []) ok.declared ok.active ok.frame ok.aligned
      (by rw [List.append_nil];exact machine.init _) time depth room j.oracle j.root
  have ready := ok.write typed fixed d ids
  refine ⟨_,c,n+1,tc,by omega,?_,?_,ready,?_⟩
  · exact Nat.add_le_add_left dc s.next
  · exact Nat.le_trans used (Nat.add_le_add_left dc ids.length)
  exact Fork.join ran (pop (tick := tick+c) (k := k) pos ready)

#print axioms join
#print axioms Ready.weaken
#print axioms Ready.write
#print axioms pop
#print axioms block
end Makoto.S1.HostReserve.StaticBox.Lap
